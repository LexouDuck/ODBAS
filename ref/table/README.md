
# Explanation

This folder holds a large spreadsheet and a set of proofs to go along with it, which serves as examples for algebraic properties. This can be a useful educational tool for those studying set/group/category theory, as well as a handy cheat-sheet to refer back to.



# Explanation of the proof syntax

Beyond the conventional symbols used in mathematical notation for propositional logic and proofs, there are some propositional symbols used in the proofs here - such that the proofs need no natural language. These symbols occur at the beginning of the line, so as to allow the reader to know what kind of statement will be expressed.

```py
⊦ ... # we will try to prove that ...    # express the proof's goal
† ... # it is true that ...              # express axiomatic truth, or refer to external theorem/proof
‡ ... # it is absurd that ...            # express a contradiction
∷ ... # supposing ...                    # express the beginning of a conditional supposition
∴ ... # therefore ...                    # express deductive truth, referring to previous statements
∵ ... # because ...                      # express a previously known truth, which serves to explain following deduction
```
