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



-- module BridgePPathP {ℓ} (A : (@tick x : BI) → I → Type ℓ)
--                    {a00 : A bi0 i0} {a10 : A bi1 i0} {a01 : A bi0 i1} {a11 : A bi1 i1}
--                    (left : PathP (λ i → A bi0 i) a00 a01) (right : PathP (λ i → A bi1 i) a10 a11)
--                    {down : BridgeP (λ x → A x i0) a00 a10} {up : BridgeP (λ x → A x i1) a01 a11} where

--   bridgePPathP : BridgeP (λ x → PathP (λ i → A x i) (down x) (up x)) left right →
--                  PathP (λ i → BridgeP (λ x → A x i) (left i) (right i)) down up
--   bridgePPathP q = λ i x → q x i

  bdg-retract : ∀ (Q : BridgeP (λ x → Type ℓ) A0 A1) → to-bridge (to-rel Q) ≡ Q
  bdg-retract Q = BridgePPathP.bridgePPathP 
                    (λ x i → Type ℓ)
                    refl
                    refl
                    λ x → {!ua ?!}


--   --         up x
--   --       ---->-----
--   --       |        |
--   --left i |        |right i
--   --       |        |
--   --       ---->-----
--   --         down x
--   -- 
--   --   ^ i:I
--   --   |
--   --   -- > x : BI
-- module SmTest {ℓ} {A0 A1 : Type ℓ} (Q : BridgeP (λ x → Type ℓ) A0 A1) where

--   thing : A0 ≡ A0
--   thing = ua {!!}

  -- prim^gel : ∀ {ℓ} {A0 A1 : Type ℓ} {R : A0 → A1 → Type ℓ}
  --              (M0 : A0) (M1 : A1) (P : R M0 M1) (@tick r : BI) →
  --              primGel A0 A1 R r
