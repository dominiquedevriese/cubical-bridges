{-# OPTIONS --cubical --guarded --bridges --no-fast-reduce -v tc.prim.ungel:30 #-}
module GelExamples where

open import BridgePrims
open import BridgeExamples
open import Agda.Builtin.Bool
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Equiv.Base using (idEquiv)

-- ------------------------------------------------------------------------
-- -- Gel Types
-- ------------------------------------------------------------------------

module PlayGel {ℓ} {A0 A1 : Type ℓ} {R : A0 → A1 → Type ℓ} where

  -- BOUNDARY for Gel type
  boundary0-Gel : primGel A0 A1 R bi0 ≡ A0
  boundary0-Gel i = A0

  boundary1-Gel : primGel A0 A1 R bi1 ≡ A1
  boundary1-Gel i = A1


  -- BOUNDARY for gel
  boundary0-gel : (M0 : A0) (M1 : A1) (P : R M0 M1) → prim^gel {R = R} M0 M1 P bi0 ≡ M0
  boundary0-gel M0 M1 P i = M0

  boundary1-gel : (M0 : A0) (M1 : A1) (P : R M0 M1) → prim^gel {R = R} M0 M1 P bi1 ≡ M1
  boundary1-gel M0 M1 P i = M1


  -- BETA RULE for Gel
  ungel-gel : (M1 : A1) (M0 : A0) (P : R M0 M1) →
    prim^ungel {R = R} ( λ x → prim^gel {R = R} M0 M1 P x ) ≡ P
  ungel-gel M1 M0 P i = P


  -- ETA for Gel
  eta-Gel : (Q : (@tick x : BI) → primGel A0 A1 R x) (@tick r : BI )  → 
    Q r ≡ prim^gel {R = R} (Q bi0) (Q bi1) (prim^ungel {R = R} Q) r
  eta-Gel Q r i = Q r



module Relativity {ℓ} {A0 A1 : Type ℓ} where

  to-rel : BridgeP (λ x → Type ℓ) A0 A1    →    (A0 → A1 → Type ℓ)
  to-rel C = λ a0 a1 → BridgeP (λ x → C x) a0 a1

  to-bridge : (A0 → A1 → Type ℓ)    →    BridgeP (λ x → Type ℓ) A0 A1
  to-bridge R = λ x → primGel A0 A1 R x

  rel-retract : ∀ (R : A0 → A1 → Type ℓ) → to-rel (to-bridge R) ≡ R
  rel-retract R = funExt λ a0 →
                  funExt λ a1 → isoToPath (iso
                    (λ q → prim^ungel (λ j → q j))
                    (λ p x → prim^gel {R = R} a0 a1 p x)
                    (λ p →  refl)
                    (λ q → refl))

  -- line-ua : (Q : BridgeP (λ x → Type ℓ) A0 A1) (@tick x : BI) →
  --                             ( Iso (to-bridge (to-rel Q) x)  (Q x) ) ≃
  --                             ( (to-bridge (to-rel Q) x) ≡ Q x )
  -- line-ua Q x = isoToEquiv (iso
  --                 (λ is → isoToPath is)
  --                 (λ eq → subst (λ (thing : Type ℓ) → Iso (to-bridge (to-rel Q) x) thing) eq idIso)
  --                 (λ eq → {!refl!})
  --                 {!!})


  toBrefl : {Q : BridgeP (λ x → Type ℓ) A0 A1} →
            BridgeP (λ x → Iso (to-bridge (to-rel Q) x) (Q x)) idIso idIso →
            BridgeP (λ x → (to-bridge (to-rel Q) x) ≡ Q x) refl refl
  toBrefl qis = λ x → {!!}

  bdg-retract : ∀ (Q : BridgeP (λ x → Type ℓ) A0 A1) → to-bridge (to-rel Q) ≡ Q
  bdg-retract Q = BridgePPath.bridgePPath {!!}



-- PathP : ∀ {ℓ} (A : I → Type ℓ+1) → A i0 → A i1 → Type ℓ+1
--                   (λ _ → Type ℓ)    Q x     Q x
-- Q x : Type ℓ. 

-- Path : (A : Type ℓ+1) → Type ℓ → Type ℓ → Type ℓ+1
-- Path A a b = PathP (λ _ → A) a b


