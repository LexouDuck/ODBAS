{-# OPTIONS --safe --without-K #-}

module binary.nat.mul where

open import Data.Nat using (_*_)
open import Data.Nat.Properties using (*-assoc; *-comm; *-identityʳ; *-identityˡ; *-zeroʳ; *-zeroˡ)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product using (_,_; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Negation using (contradiction)
open import Binary

well-defined : WellDefined _*_
well-defined = λ { _ _ _ _ refl refl → refl }

closed : Closed _*_
closed = λ _ _ → _ , refl

unital : Unital _*_
unital = 1 , (λ a → *-identityʳ a , *-identityˡ a) , λ y h → trans (sym (*-identityʳ y)) (proj₂ (h 1))

left-unital : LeftUnital _*_
left-unital = 1 , *-identityˡ , λ y h → trans (sym (*-identityʳ y)) (h 1)

right-unital : RightUnital _*_
right-unital = 1 , *-identityʳ , λ y h → trans (sym (*-identityˡ y)) (h 1)

left-cancellative : ¬ LeftCancellative _*_
left-cancellative = λ h → contradiction (h 0 0 1 refl) λ ()

right-cancellative : ¬ RightCancellative _*_
right-cancellative = λ h → contradiction (h 0 0 1 refl) λ ()

associative : Associative _*_
associative = *-assoc

flexible : Flexible _*_
flexible = solve-∀

left-involutory : ¬ LeftInvolutory _*_
left-involutory = λ h → contradiction (h 0 1) λ ()

semisymmetric : ¬ Semisymmetric _*_
semisymmetric = λ h → contradiction (h 0 1) λ ()

commutative : Commutative _*_
commutative = *-comm

absorbant : Absorbant _*_
absorbant = 0 , λ a → *-zeroʳ a , *-zeroˡ a

left-absorbant : LeftAbsorbant _*_
left-absorbant = 0 , *-zeroˡ

right-absorbant : RightAbsorbant _*_
right-absorbant = 0 , *-zeroʳ

idempotent : ¬ Idempotent _*_
idempotent = λ h → contradiction (h 2) λ ()

left-regular : ¬ LeftRegular _*_
left-regular = λ h → contradiction (h 2 1) λ ()

unipotent : ¬ Unipotent _*_
unipotent = λ h → contradiction (h 0 1) λ ()

left-zeropotent : ¬ LeftZeropotent _*_
left-zeropotent = λ h → contradiction (h 1 0) λ ()

right-zeropotent : ¬ RightZeropotent _*_
right-zeropotent = λ h → contradiction (h 1 0) λ ()

left-unar : ¬ LeftUnar _*_
left-unar = λ h → contradiction (h 1 0 1) λ ()

right-unar : ¬ RightUnar _*_
right-unar = λ h → contradiction (h 1 0 1) λ ()

left-zero : ¬ LeftZero _*_
left-zero = λ h → contradiction (h 1 0) λ ()

right-zero : ¬ RightZero _*_
right-zero = λ h → contradiction (h 0 1) λ ()

left-autodistributive : ¬ LeftAutodistributive _*_
left-autodistributive = λ h → contradiction (h 2 1 1) λ ()

right-autodistributive : ¬ RightAutodistributive _*_
right-autodistributive = λ h → contradiction (h 2 1 1) λ ()

moufang : Moufang _*_
moufang = solve-∀

left-alternative : LeftAlternative _*_
left-alternative = solve-∀

right-alternative : RightAlternative _*_
right-alternative = solve-∀

left-semimedial : LeftSemimedial _*_
left-semimedial = solve-∀

right-semimedial : RightSemimedial _*_
right-semimedial = solve-∀

medial : Medial _*_
medial = solve-∀

jordan-identity : JordanIdentity _*_
jordan-identity = solve-∀

central : ¬ Central _*_
central = λ h → contradiction (h 0 1 0) λ ()

right-divisible : ¬ RightDivisible _*_
right-divisible = λ h → contradiction (h 0 1) λ ()

-- Not proved here, though the rules may settle it: inversible, left-inversible, right-inversible, weakly-inversible, regular, uniquely-regular, centerless, conservative, left-divisible
