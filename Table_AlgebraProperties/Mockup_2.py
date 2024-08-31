import os
import torch
import torch.nn as nn
import torch.optim as optim
from torch.utils.data import Dataset, DataLoader
from torchtext.data.utils import get_tokenizer
from torchtext.vocab import build_vocab_from_iterator
from sklearn.model_selection import train_test_split
import numpy as np

# Define constants
LABELS = ['theorem', 'lemma']  # Categories for algebraic structures
MAX_SEQ_LEN = 200  # Max sequence length for padding
EMBEDDING_DIM = 100
HIDDEN_DIM = 64
OUTPUT_DIM = len(LABELS)
BATCH_SIZE = 16
EPOCHS = 5

# Define theorems and lemmas related to algebraic structures
algebraic_structures = {
    'theorem': [
        "In any group, the inverse of the product of two elements is the product of the inverses in the reverse order.",
        "Every finite group of prime order is cyclic.",
        "If a ring has a multiplicative identity and every non-zero element has a multiplicative inverse, then it is a field."
    ],
    'lemma': [
        "In a vector space, the zero vector is unique.",
        "The identity element in a group is unique.",
        "Every subgroup of a cyclic group is cyclic."
    ]
}

# Flatten texts and labels from the algebraic_structures dictionary
texts = []
labels = []
for label, theorems in algebraic_structures.items():
    for theorem in theorems:
        texts.append(theorem)
        labels.append(label)

# Tokenization and Vocabulary
tokenizer = get_tokenizer('basic_english')

def tokenize(text):
    return tokenizer(text)

vocab = build_vocab_from_iterator(map(tokenize, texts), specials=['<unk>', '<pad>'])
vocab.set_default_index(vocab['<unk>'])

# Dataset class
class LeanProofDataset(Dataset):
    def __init__(self, texts, labels, vocab):
        self.texts = texts
        self.labels = labels
        self.vocab = vocab
        self.label_to_index = {label: idx for idx, label in enumerate(LABELS)}

    def __len__(self):
        return len(self.texts)

    def __getitem__(self, idx):
        text = self.texts[idx]
        label = self.labels[idx]
        tokens = tokenize(text)
        indices = [self.vocab[token] for token in tokens]
        # Pad or truncate the sequence
        if len(indices) < MAX_SEQ_LEN:
            indices += [self.vocab['<pad>']] * (MAX_SEQ_LEN - len(indices))
        else:
            indices = indices[:MAX_SEQ_LEN]
        label_index = self.label_to_index[label]
        return torch.tensor(indices, dtype=torch.long), torch.tensor(label_index, dtype=torch.long)

# DataLoader
train_texts, test_texts, train_labels, test_labels = train_test_split(texts, labels, test_size=0.2)
train_dataset = LeanProofDataset(train_texts, train_labels, vocab)
test_dataset = LeanProofDataset(test_texts, test_labels, vocab)

train_loader = DataLoader(train_dataset, batch_size=BATCH_SIZE, shuffle=True)
test_loader = DataLoader(test_dataset, batch_size=BATCH_SIZE, shuffle=False)

# Neural Network Model
class SimpleNN(nn.Module):
    def __init__(self, vocab_size, embedding_dim, hidden_dim, output_dim):
        super(SimpleNN, self).__init__()
        self.embedding = nn.Embedding(vocab_size, embedding_dim)
        self.rnn = nn.RNN(embedding_dim, hidden_dim, batch_first=True)
        self.fc = nn.Linear(hidden_dim, output_dim)
        self.softmax = nn.LogSoftmax(dim=1)

    def forward(self, x):
        x = self.embedding(x)
        _, h_n = self.rnn(x)
        x = self.fc(h_n.squeeze(0))  # Correctly handling the batch dimension
        x = self.softmax(x)
        return x

# Model, Loss Function, and Optimizer
device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')
model = SimpleNN(len(vocab), EMBEDDING_DIM, HIDDEN_DIM, OUTPUT_DIM).to(device)
criterion = nn.NLLLoss()
optimizer = optim.Adam(model.parameters(), lr=0.001)

# Training Loop
for epoch in range(EPOCHS):
    model.train()
    total_loss = 0
    for inputs, targets in train_loader:
        inputs, targets = inputs.to(device), targets.to(device)
        optimizer.zero_grad()
        outputs = model(inputs)
        loss = criterion(outputs, targets)
        loss.backward()
        optimizer.step()
        total_loss += loss.item()
    print(f'Epoch {epoch+1}/{EPOCHS}, Loss: {total_loss/len(train_loader):.4f}')

# Evaluation
model.eval()
correct = 0
total = 0
with torch.no_grad():
    for inputs, targets in test_loader:
        inputs, targets = inputs.to(device), targets.to(device)
        outputs = model(inputs)
        _, predicted = torch.max(outputs, 1)
        total += targets.size(0)
        correct += (predicted == targets).sum().item()

accuracy = 100 * correct / total
print(f'Accuracy: {accuracy:.2f}%')
