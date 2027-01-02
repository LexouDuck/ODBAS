{-# OPTIONS --safe --without-K #-}

module binary.bool.or where

open import Data.Bool using (_∨_)
open import Decide
open import Relation.Nullary using (¬_)
open import Binary

well-defined : WellDefined _∨_
well-defined = decide

closed : Closed _∨_
closed = decide

unital : Unital _∨_
unital = decide

left-unital : LeftUnital _∨_
left-unital = decide

right-unital : RightUnital _∨_
right-unital = decide

inversible : ¬ Inversible _∨_
inversible = refute

left-inversible : ¬ LeftInversible _∨_
left-inversible = refute

right-inversible : ¬ RightInversible _∨_
right-inversible = refute

weakly-inversible : ¬ WeaklyInversible _∨_
weakly-inversible = refute

regular : Regular _∨_
regular = decide

uniquely-regular : UniquelyRegular _∨_
uniquely-regular = decide

left-cancellative : ¬ LeftCancellative _∨_
left-cancellative = refute

right-cancellative : ¬ RightCancellative _∨_
right-cancellative = refute

associative : Associative _∨_
associative = decide

flexible : Flexible _∨_
flexible = decide

left-involutory : ¬ LeftInvolutory _∨_
left-involutory = refute

semisymmetric : ¬ Semisymmetric _∨_
semisymmetric = refute

commutative : Commutative _∨_
commutative = decide

centerless : ¬ Centerless _∨_
centerless = refute

absorbant : Absorbant _∨_
absorbant = decide

left-absorbant : LeftAbsorbant _∨_
left-absorbant = decide

right-absorbant : RightAbsorbant _∨_
right-absorbant = decide

idempotent : Idempotent _∨_
idempotent = decide

conservative : Conservative _∨_
conservative = decide

left-regular : LeftRegular _∨_
left-regular = decide

unipotent : ¬ Unipotent _∨_
unipotent = refute

left-zeropotent : ¬ LeftZeropotent _∨_
left-zeropotent = refute

right-zeropotent : ¬ RightZeropotent _∨_
right-zeropotent = refute

left-unar : ¬ LeftUnar _∨_
left-unar = refute

right-unar : ¬ RightUnar _∨_
right-unar = refute

left-zero : ¬ LeftZero _∨_
left-zero = refute

right-zero : ¬ RightZero _∨_
right-zero = refute

left-autodistributive : LeftAutodistributive _∨_
left-autodistributive = decide

right-autodistributive : RightAutodistributive _∨_
right-autodistributive = decide

moufang : Moufang _∨_
moufang = decide

left-alternative : LeftAlternative _∨_
left-alternative = decide

right-alternative : RightAlternative _∨_
right-alternative = decide

left-semimedial : LeftSemimedial _∨_
left-semimedial = decide

right-semimedial : RightSemimedial _∨_
right-semimedial = decide

medial : Medial _∨_
medial = decide

jordan-identity : JordanIdentity _∨_
jordan-identity = decide

central : ¬ Central _∨_
central = refute

left-divisible : ¬ LeftDivisible _∨_
left-divisible = refute

right-divisible : ¬ RightDivisible _∨_
right-divisible = refute
