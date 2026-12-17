module
public import Proofs.homogenize_polynomial_scaling

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace functor_with_localization_lift
variable {T : functor_structure ρ} {t : ℕ} {E : functor_with_localization_lift T t}

def is_diagonal_index (r t : ℕ) (c : Fin (card_minus_one r t + 1)) : Prop :=
  (index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none

theorem diagonal_index_characterization (c : Fin (card_minus_one r t + 1)) :
    is_diagonal_index r t c ↔ ∃ b, c = (index r t).symm (b, b, none) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(index r t c).1, (index r t).injective ?_⟩
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (Prod.ext h1 h2)
  · rintro ⟨b, rfl⟩
    simp [is_diagonal_index]

namespace auxiliary_structure_neighborhood_homogeneous_units
variable (D : E.auxiliary_structure_neighborhood_homogeneous_units) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (card_minus_one r t + 1)) k}

def solution_point_data {R : Type} [CommRing R] [Algebra k R] (P : E.tree_truncation_data R) (c : Fin (card_minus_one r t + 1))
    (y : Fin (card_minus_one r t + 1) → R) : Prop :=
  (is_diagonal_index r t c ∨ Subsingleton R) ∧ ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (h : T.solution_point_data (E.proj P) (index r t c).1 x),
    P = D.sec (index r t c).1 R ⟨x, T.valuation_condition_equiv_invariance h⟩ + E.normalized_weyl_element (.ofMul u) ∧ y = D.pad_with_one (index r t c).1 x u

private theorem exists_unit_decomposition {R : Type} [CommRing R] [Algebra k R] {P : E.tree_truncation_data R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.solution_point_data (E.proj P) b x) :
    ∃ u : Fin t → Rˣ, P = D.sec b R ⟨x, T.valuation_condition_equiv_invariance h⟩ + E.normalized_weyl_element (.ofMul u) := by
  have h0 : E.proj (P - D.sec b R ⟨x, T.valuation_condition_equiv_invariance h⟩) = 0 := by
    rw [map_sub, T.ext (D.shift_le_proj b R ⟨x, T.valuation_condition_equiv_invariance h⟩) h, sub_self]
  obtain ⟨u, hu⟩ := (E.exact _).1 h0
  exact ⟨Additive.toMul u, by rw [ofMul_toMul, hu]; abel⟩

private theorem decomposition_at_index {R : Type} [CommRing R] [Algebra k R] {P : E.tree_truncation_data R} {c : Fin (card_minus_one r t + 1)}
    {b : Fin (r + 1)} {x : Fin (r + 1) → R} {u : Fin t → Rˣ} (hc : is_diagonal_index r t c ∨ Subsingleton R)
    (hb : (index r t c).1 = b) (h : T.solution_point_data (E.proj P) b x) (hP : P = D.sec b R ⟨x, T.valuation_condition_equiv_invariance h⟩ + E.normalized_weyl_element (.ofMul u)) :
    D.solution_point_data P c (D.pad_with_one b x u) := by
  subst hb
  exact ⟨hc, x, u, h, hP, rfl⟩

private theorem reconstruct_coefficient {R : Type} [CommRing R] [Algebra k R] {Q : T.tree_truncation_data R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.solution_point_data Q b x) (u : Fin t → Rˣ) (l : Fin (r + 1)) :
    D.pad_with_one b x u ((index r t).symm (b, l, none)) = x l := by
  simp only [pad_with_one, Equiv.apply_symm_apply, eval_unit_option_none_equals_one, mul_one, D.shift_le_implies b R Q x h]

private theorem reconstruct_unit {R : Type} [CommRing R] [Algebra k R] {Q : T.tree_truncation_data R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.solution_point_data Q b x) (u : Fin t → Rˣ) (j : Fin t) :
    D.pad_with_one b x u ((index r t).symm (b, b, some (j, true))) = u j := by
  simp only [pad_with_one, Equiv.apply_symm_apply, D.shift_le_implies b R Q x h, (T.valuation_condition_equiv_invariance h).1, eval_unit_option, one_mul]

private theorem decomposition_uniqueness_scaling {R : Type} [CommRing R] [Algebra k R] {Q : T.tree_truncation_data R} {b b' : Fin (r + 1)}
    {x x' : Fin (r + 1) → R} (hx : T.solution_point_data Q b x) (hx' : T.solution_point_data Q b' x') {u u' : Fin t → Rˣ}
    (h : D.sec b R ⟨x, T.valuation_condition_equiv_invariance hx⟩ + E.normalized_weyl_element (.ofMul u) = D.sec b' R ⟨x', T.valuation_condition_equiv_invariance hx'⟩ + E.normalized_weyl_element (.ofMul u')) :
    D.pad_with_one b x u = x b' ^ (D.N + 1) • D.pad_with_one b' x' u' := by
  have hd : D.sec b R ⟨x, T.valuation_condition_equiv_invariance hx⟩ - D.sec b' R ⟨x', T.valuation_condition_equiv_invariance hx'⟩ = E.normalized_weyl_element (.ofMul (u' / u)) := by
    rw [ofMul_div, map_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]
  have hxx := T.shift_le_eq_smul hx hx'
  funext c
  have hp : eval_unit_option u' (index r t c).2.2 = eval_unit_option (u' / u) (index r t c).2.2 * eval_unit_option u (index r t c).2.2 := by
    rw [← eval_unit_option_mul, div_mul_cancel]
  simp only [pad_with_one, Pi.smul_apply, smul_eq_mul]
  rw [D.h_valuation_property b b' R Q x x' hx hx' _ hd, hp, congrFun hxx (index r t c).2.1, Pi.smul_apply, smul_eq_mul]
  ring

section
variable (hT : ∀ j, T.good_parametrization_structure j) (hV : D.vanishing_at_points ρ') (hC : D.is_data_bundle ρ')
include hT hV hC

theorem decomposition_implies_root_and_unit {R : Type} [CommRing R] [Algebra k R] {P : E.tree_truncation_data R} {j x} (h : D.solution_point_data P j x) :
    x j = 1 ∧ ∀ i, aeval x (ρ' i) = 0 := by
  obtain ⟨hc, x0, u, h0, -, rfl⟩ := h
  refine ⟨?_, hV R _ x0 u (T.valuation_condition_equiv_invariance h0).1 (T.valuation_condition_equiv_invariance h0).2⟩
  rcases hc with hc | hc
  · have hj : j = (index r t).symm ((index r t j).1, (index r t j).1, none) :=
      (index r t).injective (by rw [Equiv.apply_symm_apply]; exact Prod.ext rfl (Prod.ext hc.1 hc.2))
    have h2 := D.reconstruct_coefficient h0 u (index r t j).1
    rw [← hj] at h2
    rw [h2, (T.valuation_condition_equiv_invariance h0).1]
  · exact Subsingleton.elim _ _

theorem decomposition_index_validity {R : Type} [CommRing R] [Algebra k R] [Nontrivial R] {P : E.tree_truncation_data R} {j x} (h : D.solution_point_data P j x) :
    is_diagonal_index r t j :=
  h.1.resolve_right (not_subsingleton R)

theorem existence_from_valid_data {R : Type} [CommRing R] [Algebra k R] {j} {x : Fin (card_minus_one r t + 1) → R}
    (hj : is_diagonal_index r t j) (h1 : x j = 1) (h0 : ∀ i, aeval x (ρ' i) = 0) : ∃ P : E.tree_truncation_data R, D.solution_point_data P j x := by
  obtain ⟨b, rfl⟩ := (diagonal_index_characterization j).1 hj
  obtain ⟨x0, u, hb, hρ, rfl⟩ := hC R b x h1 h0
  have cone_witt_cond : T.solution_point_data (E.proj (D.sec b R ⟨x0, hb, hρ⟩ + E.normalized_weyl_element (.ofMul u))) b x0 := by
    rw [map_add, (E.exact (E.normalized_weyl_element (.ofMul u))).2 ⟨_, rfl⟩, add_zero]
    exact D.shift_le_proj b R _
  exact ⟨_, D.decomposition_at_index (Or.inl hj) (congrArg Prod.fst (Equiv.apply_symm_apply _ _)) cone_witt_cond rfl⟩

theorem unique_solution_of_truncated_system {R : Type} [CommRing R] [Algebra k R] {P Q : E.tree_truncation_data R} {j x} (hP : D.solution_point_data P j x) (hQ : D.solution_point_data Q j x) :
    P = Q := by
  obtain ⟨-, x0, u, h0, hP, rfl⟩ := hP
  obtain ⟨-, x1, u1, h1, hQ, hxy⟩ := hQ
  have hx : x0 = x1 := funext fun l => by
    have := congrFun hxy ((index r t).symm ((index r t j).1, l, none))
    rwa [D.reconstruct_coefficient h0 u, D.reconstruct_coefficient h1 u1] at this
  subst hx
  have hu : u = u1 := funext fun m => Units.ext (by
    have := congrFun hxy ((index r t).symm ((index r t j).1, (index r t j).1, some (m, true)))
    rwa [D.reconstruct_unit h0 u, D.reconstruct_unit h1 u1] at this)
  subst hu
  exact hP.trans hQ.symm

theorem decomposition_data_scaling {R : Type} [CommRing R] [Algebra k R] {P : E.tree_truncation_data R} {i j x y} (hx : D.solution_point_data P j x)
    (hy : D.solution_point_data P i y) : x = x i • y := by
  have hy1 := (D.decomposition_implies_root_and_unit hT hV hC hy).1
  obtain ⟨-, x0, u, h0, hP0, rfl⟩ := hx
  obtain ⟨-, x1, u1, h1, hP1, rfl⟩ := hy
  rw [D.decomposition_uniqueness_scaling h0 h1 (hP0.symm.trans hP1), Pi.smul_apply, hy1, smul_eq_mul, mul_one]

theorem decomposition_smul_transfer {R : Type} [CommRing R] [Algebra k R] {P : E.tree_truncation_data R} {i j x} {u : R} (hi : is_diagonal_index r t i)
    (hx : D.solution_point_data P j x) (hu : u * x i = 1) : D.solution_point_data P i (u • x) := by
  obtain ⟨-, x0, w, h0, hP0, rfl⟩ := hx
  obtain ⟨b', rfl⟩ := (diagonal_index_characterization i).1 hi
  have hib : index r t ((index r t).symm (b', b', none)) = (b', b', none) := Equiv.apply_symm_apply _ _
  have hxi : D.pad_with_one (index r t j).1 x0 w ((index r t).symm (b', b', none)) = x0 b' ^ (D.N + 1) := by
    simp only [pad_with_one, hib, D.h_none_eq_x_pow, eval_unit_option_none_equals_one, mul_one, map_pow, aeval_X]
    ring
  rw [hxi] at hu
  have h1 := T.smul (hT b') h0 (show u * x0 b' ^ D.N * x0 b' = 1 by rw [← hu]; ring)
  obtain ⟨period_matrix_col0, hP1⟩ := D.exists_unit_decomposition h1
  rw [D.decomposition_uniqueness_scaling h0 h1 (hP0.symm.trans hP1), smul_smul, hu, one_smul]
  exact D.decomposition_at_index (Or.inl hi) (congrArg Prod.fst hib) h1 hP1

theorem decomposition_map_compat {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {P : E.tree_truncation_data R}
    {j x} (h : D.solution_point_data P j x) : D.solution_point_data (E.map f P) j fun l => f (x l) := by
  obtain ⟨hc, x0, u, h0, hP, rfl⟩ := h
  have h1 : T.solution_point_data (E.proj (E.map f P)) (index r t j).1 fun l => f (x0 l) := by
    rw [E.proj_map]
    exact T.divisibility_condition_sigma_equiv f h0
  have hP1 : E.map f P = D.sec (index r t j).1 S ⟨_, T.valuation_condition_equiv_invariance h1⟩ +
      E.normalized_weyl_element (.ofMul fun m => Units.map (f : R →* S) (u m)) := by
    conv_lhs => rw [hP, map_add, E.functor_lift, D.phi_sec_eq_id _ R S f _ ⟨_, T.valuation_condition_equiv_invariance h1⟩ fun l => rfl]
  have hc' : is_diagonal_index r t j ∨ Subsingleton S := hc.imp id fun hR =>
    subsingleton_of_zero_eq_one (by simpa using congrArg f (@Subsingleton.elim R hR 0 1))
  have hu : ∀ ε, eval_unit_option (fun m => Units.map (f : R →* S) (u m)) ε = f (eval_unit_option u ε) :=
    eval_unit_option_map (f : R →+* S) u
  convert D.decomposition_at_index hc' rfl h1 hP1 using 1
  funext c
  simp only [pad_with_one, map_mul, hu]
  rw [comp_aeval_apply]

theorem decomposition_exists_over_field {L : Type} [Field L] [Algebra k L] (P : E.tree_truncation_data L) : ∃ j x, D.solution_point_data P j x := by
  obtain ⟨b, x0, h0⟩ := T.cover (E.proj P)
  obtain ⟨u, hP⟩ := D.exists_unit_decomposition h0
  exact ⟨_, _, D.decomposition_at_index (Or.inl ((diagonal_index_characterization _).2 ⟨b, rfl⟩))
    (congrArg Prod.fst (Equiv.apply_symm_apply _ _)) h0 hP⟩

theorem decomposition_zariski_open {R : Type} [CommRing R] [Algebra k R] (P : E.tree_truncation_data R) (j) : ∃ I : Ideal R,
    ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (∃ y, D.solution_point_data (E.map f P) j y) ↔ I.map f = ⊤ := by
  by_cases hj : is_diagonal_index r t j
  · obtain ⟨I, hI⟩ := T.isOpen (E.proj P) (index r t j).1
    refine ⟨I, fun S _ _ f => ?_⟩
    rw [← hI S f]
    constructor
    · rintro ⟨y, -, x0, u, h0, -, -⟩
      rw [E.proj_map] at h0
      exact ⟨x0, h0⟩
    · rintro ⟨x0, h0⟩
      rw [← E.proj_map] at h0
      obtain ⟨u, hP⟩ := D.exists_unit_decomposition h0
      exact ⟨_, D.decomposition_at_index (Or.inl hj) rfl h0 hP⟩
  · refine ⟨⊥, fun S _ _ f => ?_⟩
    rw [Ideal.map_bot]
    constructor
    · rintro ⟨y, hc, -⟩
      haveI := hc.resolve_left hj
      exact (Ideal.eq_top_iff_one _).2 (by rw [Subsingleton.elim (1 : S) 0]; exact zero_mem _)
    · intro htop
      haveI : Subsingleton S := subsingleton_of_zero_eq_one (Ideal.mem_bot.1 ((Ideal.eq_top_iff_one _).1 htop)).symm
      obtain ⟨I, hI⟩ := T.isOpen (E.proj (E.map f P)) (index r t j).1
      obtain ⟨x0, h0⟩ := (hI S (AlgHom.id k S)).2
        ((Ideal.eq_top_iff_one _).2 (by rw [Subsingleton.elim (1 : S) 0]; exact zero_mem _))
      rw [T.map_id] at h0
      obtain ⟨u, hP⟩ := D.exists_unit_decomposition h0
      exact ⟨_, D.decomposition_at_index (Or.inr inferInstance) rfl h0 hP⟩

end

def group (hT : ∀ j, T.good_parametrization_structure j) (hV : D.vanishing_at_points ρ') (hC : D.is_data_bundle ρ') : functor_structure ρ' where
  tree_truncation_data := E.tree_truncation_data
  map := E.map
  map_id := E.map_id
  map_map := E.map_map
  good_parametrization_structure := is_diagonal_index r t
  solution_point_data := D.solution_point_data
  valuation_condition_equiv_invariance := D.decomposition_implies_root_and_unit hT hV hC
  affine_open_contains_evaluation_range := D.decomposition_index_validity hT hV hC
  existence_of_specialization_graded_lifts_homogeneous := D.existence_from_valid_data hT hV hC
  ext := D.unique_solution_of_truncated_system hT hV hC
  shift_le_eq_smul := D.decomposition_data_scaling hT hV hC
  smul := D.decomposition_smul_transfer hT hV hC
  divisibility_condition_sigma_equiv := D.decomposition_map_compat hT hV hC
  cover := D.decomposition_exists_over_field hT hV hC
  isOpen := D.decomposition_zariski_open hT hV hC

end auxiliary_structure_neighborhood_homogeneous_units
end functor_with_localization_lift
end valuation_height_bounds_3.derivation_height_main
