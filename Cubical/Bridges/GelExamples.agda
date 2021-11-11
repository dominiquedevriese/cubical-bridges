{-# OPTIONS --cubical --guarded --bridges --no-fast-reduce -v tc.prim.ungel:30 #-}
module GelExamples where

open import BridgePrims
open import BridgeExamples
open import ExtentExamples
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



-- pointwise equiv gives a bridge of equiv
module PequivBridgeP {ℓ} {A B : (@tick x : BI) → Type ℓ} (I0 : A bi0 ≃ B bi0) (I1 : A bi1 ≃ B bi1) where

  pequivBridgeP : ∀ (H : (a0 : A bi0) (a1 : A bi1) → BridgeP A a0 a1 ≃ BridgeP B (I0 .fst a0) (I1 .fst a1)) →
                  BridgeP (λ x → A x ≃ B x) I0 I1
  pequivBridgeP H = subst2 (λ e0 e1 → BridgeP (λ x → A x ≃ B x) e0 e1) (pathToEquiv-ua I0)  (pathToEquiv-ua I1)
                    (ChangeLine.change-line (λ x → A x ≡ B x) (λ x → A x ≃ B x) (ua I0) (ua I1)
                    (λ x p → pathToEquiv p)
                    {!!})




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


  bdg-retract : ∀ (Q : BridgeP (λ x → Type ℓ) A0 A1) → to-bridge (to-rel Q) ≡ Q
  bdg-retract Q = BridgePPath.bridgePPath (subst2 (λ ra0 ra1 → BridgeP (λ x → to-bridge (to-rel Q) x ≡ Q x) ra0 ra1) uaIdEquiv uaIdEquiv
                    (ChangeLine.change-line (λ x → to-bridge (to-rel Q) x ≃ Q x) (λ x → to-bridge (to-rel Q) x ≡ Q x) (idEquiv A0) (idEquiv A1)
                      (λ x → λ e → ua e) ?)) --tc this leads to __IMPOSSIBLE__



