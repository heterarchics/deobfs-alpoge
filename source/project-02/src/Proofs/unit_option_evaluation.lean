module
public import Proofs.universal_mapping_property

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace functor_with_localization_lift

abbrev index_type_resolution_approximation_system (r t : ℕ) : Type := Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool)

def card_minus_one (r t : ℕ) : ℕ := Fintype.card (index_type_resolution_approximation_system r t) - 1

theorem card_index_type_eq_succ (r t : ℕ) : Fintype.card (index_type_resolution_approximation_system r t) = card_minus_one r t + 1 :=
  (Nat.sub_add_cancel Fintype.card_pos).symm

def index (r t : ℕ) : Fin (card_minus_one r t + 1) ≃ index_type_resolution_approximation_system r t :=
  (Fintype.equivFinOfCardEq (card_index_type_eq_succ r t)).symm

def eval_unit_option {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) : Option (Fin t × Bool) → R
  | none => 1
  | some (j, true) => (u j : R)
  | some (j, false) => ((u j)⁻¹ : Rˣ)

@[simp] theorem eval_unit_option_none_equals_one {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) : eval_unit_option u none = 1 := rfl

theorem eval_unit_option_mul {t : ℕ} {R : Type} [CommRing R] (u s : Fin t → Rˣ) (ε : Option (Fin t × Bool)) :
    eval_unit_option (u * s) ε = eval_unit_option u ε * eval_unit_option s ε := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [eval_unit_option, mul_comm]

theorem eval_unit_option_map {t : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin t → Rˣ)
    (ε : Option (Fin t × Bool)) : eval_unit_option (fun j => Units.map (f : R →* S) (u j)) ε = f (eval_unit_option u ε) := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [eval_unit_option]

theorem eval_unit_option_is_unit {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) (ε : Option (Fin t × Bool)) :
    IsUnit (eval_unit_option u ε) := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [eval_unit_option]

variable {T : functor_structure ρ} {t : ℕ}

structure auxiliary_structure_neighborhood_homogeneous_units (E : functor_with_localization_lift T t) where
  sec : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R],
    {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} → E.tree_truncation_data R
  shift_le_proj : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] x, T.solution_point_data (E.proj (sec b R x)) b x.1
  phi_sec_eq_id : ∀ (b : Fin (r + 1)) (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) x y, (∀ l, y.1 l = f (x.1 l)) → E.map f (sec b R x) = sec b S y
  N : ℕ
  H : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k
  h_none_eq_x_pow : ∀ b b', H b b' none = MvPolynomial.X b' ^ N
  shift_le_implies : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (Q : T.tree_truncation_data R) x, T.solution_point_data Q b x →
    ∀ ε, aeval x (H b b ε) = 1
  h_valuation_property : ∀ (b b' : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (Q : T.tree_truncation_data R) (x x' : Fin (r + 1) → R)
    (hx : T.solution_point_data Q b x) (hx' : T.solution_point_data Q b' x') (s : Fin t → Rˣ),
    sec b R ⟨x, T.valuation_condition_equiv_invariance hx⟩ - sec b' R ⟨x', T.valuation_condition_equiv_invariance hx'⟩ = E.normalized_weyl_element (.ofMul s) →
    ∀ b'' ε, aeval x (H b b'' ε) = x b' ^ N * aeval x' (H b' b'' ε) * eval_unit_option s ε
  shift_le_zero : ∀ (b b' : Fin (r + 1)) (L : Type) [Field L] [Algebra k L] (Q : T.tree_truncation_data L) x, T.solution_point_data Q b x → x b' = 0 →
    ∀ ε, aeval x (H b b' ε) = 0

variable {E : functor_with_localization_lift T t}

def auxiliary_structure_neighborhood_homogeneous_units.pad_with_one (D : E.auxiliary_structure_neighborhood_homogeneous_units) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) : Fin (card_minus_one r t + 1) → R :=
  fun c => x (index r t c).2.1 * aeval x (D.H b (index r t c).1 (index r t c).2.2) * eval_unit_option u (index r t c).2.2

end functor_with_localization_lift
end valuation_height_bounds_3.derivation_height_main
