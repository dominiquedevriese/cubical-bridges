{-# OPTIONS --cubical --guarded --bridges --no-fast-reduce #-}
module GelExamples where

open import BridgePrims
open import Agda.Builtin.Bool
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma.Properties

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
                  funExt λ a1 → ua (
                    (λ q → prim^ungel (λ j → q j)) , 
                    record { equiv-proof = λ p →
                      ((λ x → prim^gel {R = R} a0 a1 p x) , ?) ,
                      λ qq → ΣPathP ((subst (λ pp → (λ x → prim^gel a0 a1 pp x) ≡ fst qq) (snd qq) refl) , (λ i → {!!})) })




  -- prim^gel : ∀ {ℓ} {A0 A1 : Type ℓ} {R : A0 → A1 → Type ℓ}
  --              (M0 : A0) (M1 : A1) (P : R M0 M1) (@tick r : BI) →
  --              primGel A0 A1 R r
