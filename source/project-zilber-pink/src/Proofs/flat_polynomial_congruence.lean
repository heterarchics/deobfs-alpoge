import Proofs.root_group_representability
import Proofs.discrete_valuation_conjugate_box
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R] {Λ : lie_algebra_basis_structure l} {A : Subring R} {Ψ ker_cod_restrict : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : sq_matrix n R}

open IsLocalRing
variable {s : List (Fin n)} {a b y z : vec_2 n R}
theorem B_F_zero_is_zero (s : List (Fin n)) : F H s (0 : vec_2 n R) = 1 := by simp [F, x_at_zero_is_one]
theorem not_in_set_at_k_implies_not_in_set_at_k_succ {S : Set (Fin l → ℤ)} {k : ℕ} {v} (h : v ∉ tower_10_pow_100 S ν k) : v ∉ tower_10_pow_100 S ν (k + 1) := fun c => h ⟨c.1, by have := c.2; omega⟩
theorem F_invariant_under_zero_filter (p : Fin n → Bool) (h : ∀ i ∈ s, p i = false → a i = 0) : F H (s.filter p) a = F H s a := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have := ih fun j q => h j (List.mem_cons_of_mem _ q)
    simp only [F] at this ⊢
    cases e : p i
    · rw [List.filter_cons_of_neg (by simp [e]), this, List.map_cons, List.prod_cons, h i List.mem_cons_self e, x_at_zero_is_one, one_mul]
    · rw [List.filter_cons_of_pos e, List.map_cons, List.prod_cons, this, List.map_cons, List.prod_cons]
theorem ring_hom_commutes_with_F {R' : Type} [CommRing R'] (φ : R →+* R') (h : IsUnit (2 : R)) (s) (a : vec_2 n R) :
    φ.mapMatrix (F H s a) = F H s fun i => φ (a i) := by
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => map_x_component _ h i _)
variable (A) in
structure poly_degree_bound_structure (ρ : R → R) : Prop where
  sub : ∀ z, ρ z - z ∈ A
  eq : ∀ z z', z - z' ∈ A → ρ z = ρ z'
  zero : ρ 0 = 0
theorem main_result (A : Subring R) : ∃ ρ, poly_degree_bound_structure A ρ := by
  let o : R → R := fun z => (QuotientAddGroup.mk z : R ⧸ A.toAddSubgroup).out
  have h : ∀ z, o z - z ∈ A := fun z => (QuotientAddGroup.eq_iff_sub_mem (N := A.toAddSubgroup)).1 (QuotientAddGroup.out_eq' _)
  refine ⟨fun z => o z - o 0, fun z => ?_, fun z z' e => ?_, sub_self _⟩
  · convert sub_mem (h z) (h 0) using 1; ring
  · simp only [o, (QuotientAddGroup.eq_iff_sub_mem (N := A.toAddSubgroup)).2 e]
section
variable (γ : hypothesis_structure_nonzero_weights H R) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ tower_10_pow_100 Λ ν 0)
include γ nd hs
theorem swap_sum_components (hy : ∀ i, i ∉ s → y i = 0) (norm_nonneg_z : ∀ i, i ∉ s → z i = 0) (e : F H s (a + y) = F H s a * F H s z) (k : ℕ)
    (hz : ∀ i, H.wt i ∉ tower_10_pow_100 Λ ν k → z i = 0) : ∀ i, H.wt i ∉ tower_10_pow_100 Λ ν (k + 1) → y i = z i := by
  have h1 := fun i => (hs i).1
  have submatrix_2 : ∀ y : vec_2 n R, (∀ i, i ∉ s → y i = 0) → (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum = ad H.L R y := fun y b => by
    rw [← List.sum_toFinset _ nd, ad_linear_expansion]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ c => by rw [b i (mt List.mem_toFinset.2 c), zero_smul]
  have C : ∀ k, (∀ i, H.wt i ∉ tower_10_pow_100 Λ ν k → y i = 0) → (∀ i, H.wt i ∉ tower_10_pow_100 Λ ν k → z i = 0) → ∀ i, H.wt i ∉ tower_10_pow_100 Λ ν (k + 1) → y i = z i :=
    fun k p q i r => by
      have d1 := (γ.perturbation_filtration (cone_closed_under_addition_root_group_frobenius Λ) h1 a p).2
      obtain ⟨d2, d3⟩ := γ.perturbation_filtration (cone_closed_under_addition_root_group_frobenius Λ) h1 0 q
      rw [zero_add, B_F_zero_is_zero] at d2 d3
      rw [submatrix_2 y hy, e] at d1
      rw [submatrix_2 z norm_nonneg_z] at d3
      have D4_vec_mul_injective := mem_filter_decreasing (product_in_filtration_algebraic_group_decomposition (cone_closed_under_addition_root_group_frobenius Λ) (γ.monomial_in_augmentation_invertible (cone_closed_under_addition_root_group_frobenius Λ) h1 a).1.2 d2) (show k + 1 ≤ _ by omega)
      exact sub_eq_zero.1 (γ.support_function_set (y := y - z) (by rw [ad_subtractive_simultaneous_diagonalization_lie]; convert sub_mem (add_mem D4_vec_mul_injective d3) d1 using 1; noncomm_ring) r)
  induction k with
  | zero => exact C 0 (fun i r => hy i (mt (hs i).1 r)) hz
  | succ k ih => exact C (k + 1) (fun i r => (ih (fun j t => hz j (not_in_set_at_k_implies_not_in_set_at_k_succ t)) i r).trans (hz i r)) hz
theorem zero_coefficient_from_weight_bound (h : ∀ i, i ∉ s → a i = 0) (hg : F H s a ∈ p_adic_field_data H Λ ⊤ μ) (hi : H.wt i ⬝ᵥ μ ≤ 0) : a i = 0 := by
  have p := (γ.monomial_in_augmentation_invertible (cone_closed_under_addition_root_group_frobenius Λ) (fun i => (hs i).1) a).1
  have hS : ∀ v ∈ tower_10_pow_100 Λ μ 0, ∀ w ∈ tower_10_pow_100 Λ μ 0, v + w ∈ tower_10_pow_100 Λ μ 0 := fun v c w d =>
    ⟨add_mem c.1 d.1, by have := c.2; have := d.2; rw [add_dotProduct]; omega⟩
  have m : ∀ j, j ∈ s.filter (fun j => 0 < H.wt j ⬝ᵥ μ) ↔ j ∈ s ∧ 0 < H.wt j ⬝ᵥ μ := by simp
  obtain ⟨b, ⟨bound_iterated, k_leq_R_bound⟩, -⟩ := γ.mem_open_map_mul (ν := ν) (g := F H s a) hS (nd.filter fun j => 0 < H.wt j ⬝ᵥ μ) (fun j => by
    rw [m, hs]; exact ⟨fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩, fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩⟩) ⟨p.1, fun c d f =>
      (em (H.wt c - H.wt d ∈ tower_10_pow_100 Λ μ 0)).elim (fun r => p.2 c d fun t => f ⟨r, t.2⟩) (((graded_piece_characterization γ).1 hg).2 c d)⟩
  rw [F_invariant_under_zero_filter _ fun j _ c => bound_iterated j fun d => by simp [((m j).1 d).2] at c] at k_leq_R_bound
  rw [(γ.mem_open_map_mul (cone_closed_under_addition_root_group_frobenius Λ) nd hs p).unique ⟨h, rfl⟩ ⟨fun j c => bound_iterated j fun d => c ((m j).1 d).1, k_leq_R_bound⟩]
  exact bound_iterated i fun d => hi.not_gt ((m i).1 d).2
variable {ρ : R → R} (σ : poly_degree_bound_structure A ρ)
include σ
theorem residue_map_on_power_series (hg : g ∈ p_adic_field_data H Λ ⊤ ν) : ∃ a : vec_2 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, ρ (a i) = a i) ∧ ∃ v ∈ p_adic_field_data H Λ A ν, F H s a = g * v := by
  have h1 := fun i => (hs i).1
  have : ∀ k, ∃ a : vec_2 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, H.wt i ∉ tower_10_pow_100 Λ ν k → ρ (a i) = a i) ∧ ∃ v ∈ p_adic_field_data H Λ A ν, F H s a = g * v := fun k => by
    induction k with
    | zero =>
      obtain ⟨a, ⟨a1, a2⟩, -⟩ := γ.mem_open_map_mul (cone_closed_under_addition_root_group_frobenius Λ) nd hs ((graded_piece_characterization γ).1 hg)
      exact ⟨a, a1, fun i r => by rw [a1 i (mt (h1 i) r), σ.zero], 1, one_mem _, by rw [a2, mul_one]⟩
    | succ k ih =>
      obtain ⟨a, a1, a2, v, v1, v2⟩ := ih
      obtain ⟨b, ⟨bound_iterated, k_leq_R_bound⟩, -⟩ := γ.mem_open_map_mul (cone_closed_under_addition_root_group_frobenius Λ) nd hs (mul_mem (γ.monomial_in_augmentation_invertible (cone_closed_under_addition_root_group_frobenius Λ) h1 a).1 (γ.monomial_in_augmentation_invertible (cone_closed_under_addition_root_group_frobenius Λ) h1 fun i => ρ (a i) - a i).1)
      have := swap_sum_components γ nd hs (a := a) (y := b - a) (z := fun i => ρ (a i) - a i) (fun i r => by simp [a1 i r, bound_iterated i r])
        (fun i r => by simp [a1 i r, σ.zero]) (by rw [add_sub_cancel, k_leq_R_bound]) k fun i r => sub_eq_zero.2 (a2 i r)
      refine ⟨b, bound_iterated, fun i r => ?_, _, mul_mem v1 (filtration_element_in_submonoid (s := s) (a := fun i => ρ (a i) - a i) fun i r =>
        x_mem_G_prime (h1 i r).1 (h1 i r).2 (σ.sub _)), by rw [← k_leq_R_bound, v2, mul_assoc]⟩
      rw [show b i = ρ (a i) from sub_left_inj.1 (this i r)]
      exact σ.eq _ _ (σ.sub _)
  obtain ⟨k, hk⟩ := Finite.exists_le fun i => (H.wt i ⬝ᵥ ν).toNat
  obtain ⟨a, a1, a2, r⟩ := this k
  exact ⟨a, a1, fun i => a2 i fun c => by have := c.2; have := hk i; omega, r⟩
theorem uniqueness_of_invariant_coefficients (γ' : hypothesis_structure_nonzero_weights H A) (a1 : ∀ i, i ∉ s → a i = 0) (bound_iterated : ∀ i, i ∉ s → b i = 0) (a2 : ∀ i, ρ (a i) = a i) (k_leq_R_bound : ∀ i, ρ (b i) = b i)
    (h : right_divisibility H Λ A (F H s b) (F H s a)) : b = a := by
  have h1 := fun i => (hs i).1
  obtain ⟨v, v1, e⟩ := h
  obtain ⟨-, u, u1, double_submodule_via_product⟩ := γ.monomial_in_augmentation_invertible (cone_closed_under_addition_root_group_frobenius Λ) h1 a
  have p := mul_mem u1 (γ.monomial_in_augmentation_invertible (cone_closed_under_addition_root_group_frobenius Λ) h1 b).1
  rw [e, ← mul_assoc, double_submodule_via_product, one_mul] at p
  obtain ⟨z, integer_matrix_one, total_scale, rfl⟩ := factorization_via_weight_list γ' nd hs (membership_in_group_over_subring γ γ' ((graded_piece_characterization γ).2 p) (G_entries_in_A γ'.two v1))
  have : ∀ k i, H.wt i ∉ tower_10_pow_100 Λ ν k → z i = 0 := fun k => by
    induction k with
    | zero => exact fun i r => total_scale i (mt (h1 i) r)
    | succ k ih =>
      intro i r
      have q := swap_sum_components γ nd hs (a := a) (y := b - a) (fun i r => by simp [a1 i r, bound_iterated i r]) total_scale (by rw [add_sub_cancel, e]) k ih i r
      rw [← q, Pi.sub_apply, ← a2, ← k_leq_R_bound, σ.eq (b i) (a i) (by rw [← Pi.sub_apply, q]; exact integer_matrix_one i), sub_self]
  rw [show z = 0 from funext fun i => this (H.wt i ⬝ᵥ ν).toNat i fun c => by have := c.2; omega, B_F_zero_is_zero, mul_one] at e
  exact (γ.mem_open_map_mul (cone_closed_under_addition_root_group_frobenius Λ) nd hs (γ.monomial_in_augmentation_invertible (cone_closed_under_addition_root_group_frobenius Λ) h1 b).1).unique ⟨bound_iterated, rfl⟩ ⟨a1, e⟩
end
theorem unipotent_factorization (γ : hypothesis_structure_nonzero_weights H R) (ν) (hg : g ∈ p_adic_field_data H Λ ⊤ μ) : ∃ u ∈ U H ⊤ {v | v ∈ tower_10_pow_100 Λ μ 0 ∧ 0 < v ⬝ᵥ ν},
    ∃ u' ∈ U H ⊤ {v | v ∈ tower_10_pow_100 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0}, g = u * u' := by
  obtain ⟨s, nd, -, hs⟩ := list_prod_in_group (H := H) {v | v ∈ tower_10_pow_100 Λ μ 0 ∧ 0 < v ⬝ᵥ ν}
  obtain ⟨s', bilinear_form_nondegenerate_on_S, -, hs'⟩ := list_prod_in_group (H := H) {v | v ∈ tower_10_pow_100 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0}
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.mem_open_map_mul (cone_closed_under_addition_root_group_frobenius Λ) (nd.append bilinear_form_nondegenerate_on_S fun i p q => ((hs i).1 p).2.not_ge ((hs' i).1 q).2) (fun i => by
    rw [List.mem_append, hs, hs']
    exact ⟨fun c => c.elim And.left And.left, fun c => (lt_or_ge 0 _).imp (And.intro c) (And.intro c)⟩) ((graded_piece_characterization γ).1 hg)
  exact ⟨F H s a, filtration_element_in_submonoid fun i p => root_elem_in_unipotent (filtration_element_nonzero_algebraic_group_decomposition ((hs i).1 p).1) ((hs i).1 p) trivial, F H s' a,
    filtration_element_in_submonoid fun i p => root_elem_in_unipotent (filtration_element_nonzero_algebraic_group_decomposition ((hs' i).1 p).1) ((hs' i).1 p) trivial, by simp [F]⟩
theorem refine (σ : Std H) (ν : Fin l → ℤ) : ∃ μ, PerfectoidData H Λ μ ∧ ∀ i, 0 < H.wt i ⬝ᵥ μ → 0 ≤ H.wt i ⬝ᵥ ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => |H.wt i ⬝ᵥ 1|
  have k : ∀ i, H.wt i ⬝ᵥ ν < 0 → H.wt i ⬝ᵥ ((M + 1) • ν + 1) < 0 := fun i h => by
    have := abs_le.1 (hM i)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith
  refine ⟨(M + 1) • ν + 1, fun i p q e => ?_, fun i h => not_lt.1 fun c => (k i c).not_gt h⟩
  obtain ⟨j, f⟩ := weight_inverse_exists σ i
  have matrix_right_inverse := k i
  have matrix_left_inverse := k j
  rw [weight_dot_product_negation f, weight_dot_product_negation f] at matrix_left_inverse
  have z : H.wt i ⬝ᵥ ν = 0 := by omega
  rw [dotProduct_add, dotProduct_smul, z, smul_zero, zero_add] at e
  exact all_ones_satisfies_weight_condition σ i p q e
variable (ν) in
def differential_matrix_data : AddSubmonoid (Fin l → ℤ) := ⟨⟨{v | v ⬝ᵥ ν ≤ 0}, fun {a b} p q => by
  show (a + b) ⬝ᵥ ν ≤ 0; rw [add_dotProduct]; exact add_nonpos p q⟩, (zero_dotProduct ν).le⟩
theorem ring_hom_preserves_U_membership {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : g ∈ U H A Ψ) : φ.mapMatrix g ∈ U H ⊤ Ψ :=
  induction_on_U (P := fun g => φ.mapMatrix g ∈ U H ⊤ Ψ) (by rw [map_one]; exact one_mem _) (fun i p q a _ => by
    rw [map_x_component _ h2]; exact root_elem_in_unipotent p q trivial) (fun _ _ p q => by rw [map_mul]; exact mul_mem p q) h
theorem map_matrix_preserves_congruence_root_group_frobenius {R' : Type} [CommRing R'] (φ : R →+* R') (h : g ∈ approx_condition_A H R Ψ) : φ.mapMatrix g ∈ approx_condition_A H R' Ψ := fun a b f => by
  rw [RingHom.mapMatrix_apply, map_apply, h a b f, map_zero]
section
variable [IsLocalRing R] (γ : graded_hopf_algebra_structure H R)
variable (H R Λ ν) in
def e7_structure : Submonoid (sq_matrix n R) where
  carrier := {y | y ∈ G H Λ ⊤ ∧ (residue R).mapMatrix y ∈ approx_condition_A H _ (differential_matrix_data ν)}
  one_mem' := ⟨one_mem _, map_matrix_preserves_congruence_root_group_frobenius _ (diagonal_mem (zero_mem _) _)⟩
  mul_mem' := fun p q => ⟨mul_mem p.1 q.1, by rw [map_mul]; exact weight_support_mul p.2 q.2 fun _ c _ d => add_mem c d⟩
include γ
theorem graded_hopf_algebra_structure.upper_unipotent_mem_restricted_submonoid (h : g ∈ U H ⊤ Ψ) (k : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0) : g ∈ e7_structure H R Λ ν :=
  ⟨U_le_G (unipotent_weight_subset h fun i p q => (k i p q).1), map_matrix_preserves_congruence_root_group_frobenius _ (γ.tohypothesis_structure_nonzero_weights.unipotent_le_weight_submonoid (C := differential_matrix_data ν) (fun i p q => (k i p q).2) h).2⟩
theorem graded_hopf_algebra_structure.restricted_submonoid_factorization (tower_one_lower_bound : lead_unit_factorization_property H R Λ) (h : g ∈ e7_structure H R Λ ν) : ∃ v ∈ p_adic_field_data H Λ ⊤ ν, (residue R).mapMatrix v = 1 ∧
    ∃ m ∈ G H (weight_ker_subgroup Λ (-ν)) ⊤, ∃ v' ∈ p_adic_field_data H Λ ⊤ (-ν), g = v * m * v' := by
  obtain ⟨g', -, e⟩ := G_has_inverses γ.tohypothesis_structure_nonzero_weights h.1
  obtain ⟨v, v1, v', v2, m, m1, rfl⟩ := tower_one_lower_bound (-ν) g h.1 (lead_unit_from_inverse_and_weight e fun a b f => (residue_eq_zero_iff _).1
    (h.2 a b fun c => by have c : (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0 := c; rw [dotProduct_neg] at f; omega))
  rw [neg_neg] at v1
  refine ⟨v, v1, ?_, m, m1, v', v2, rfl⟩
  obtain ⟨u, u1, double_submodule_via_product⟩ := U_has_inverses γ.tohypothesis_structure_nonzero_weights v2
  obtain ⟨m', p1, p2⟩ := G_has_inverses γ.tohypothesis_structure_nonzero_weights m1
  have := mul_mem (mul_mem h (γ.upper_unipotent_mem_restricted_submonoid u1 fun i _ q => ⟨q.1, by have := q.2; rw [dotProduct_neg] at this; omega⟩))
    (show m' ∈ e7_structure H R Λ ν from ⟨G_monotone_in_Lambda inf_le_left p1, map_matrix_preserves_congruence_root_group_frobenius _ (weight_support_monotone (G_subset p1) fun v c =>
      (neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (membership_characterization_root_group_frobenius.1 c).2)).le)⟩)
  rw [mul_assoc _ v', double_submodule_via_product, mul_one, mul_assoc, p2, mul_one] at this
  have o : (1 : sq_matrix n (ResidueField R)) ∈ approx_condition_A H _ (differential_matrix_data ν) := diagonal_mem (zero_mem (differential_matrix_data ν)) _
  exact sub_eq_zero.1 (projection_zero_index ((graded_piece_characterization (Λ := Λ) (ν := ν) (γ.map (residue R)).tohypothesis_structure_nonzero_weights).1 (ring_hom_preserves_U_membership _ γ.two v1)).2 (sub_mem this.2 o)
    fun v c d => c.2.not_ge d)
theorem graded_hopf_algebra_structure.div_nat_map {ι : Type} {r : ι → sq_matrix n R} (r1 : ∀ f, r f ∈ def_root_group_frobenius H Λ ⊤) (r2 : ∀ g ∈ def_root_group_frobenius H Λ ⊤, ∃ f, ∃ t ∈ T H ⊤, g = r f * t) (ν)
    (hg : g ∈ G H Λ ⊤) : ∃ μ, ∃ u ∈ U H ⊤ {v | v ∈ tower_10_pow_100 Λ μ 0 ∧ 0 < v ⬝ᵥ ν}, ∃ y ∈ e7_structure H R Λ ν,
      g = u * y ∨ ∃ f i, H.wt i ∈ tower_10_pow_100 Λ ν 0 ∧ H.wt i ⬝ᵥ μ ≤ 0 ∧ g = r f * (u * y) := by
  have σ := γ.constant_direction_field
  obtain ⟨μ, m1, double_poly_map⟩ := refine (Λ := Λ) σ ν
  have lo : ∀ {μ} {u : sq_matrix n R}, u ∈ U H ⊤ {v | v ∈ tower_10_pow_100 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0} → u ∈ e7_structure H R Λ ν := fun h => γ.upper_unipotent_mem_restricted_submonoid h fun _ _ q => ⟨q.1.1, q.2⟩
  obtain ⟨u, a1, s, a2, y, a3, rfl⟩ := γ.existence_of_decomposition_with_ideal m1 m1.neg_2 (J := {y | y ∈ e7_structure H R Λ ν}) (one_mem (e7_structure H R Λ ν)) (fun i a p q c y hy =>
    mul_mem (show x H i a ∈ e7_structure H R Λ ν from c.elim (fun c => γ.upper_unipotent_mem_restricted_submonoid (root_elem_in_unipotent (Ψ := {H.wt i}) p rfl trivial) fun j _ e => by
        obtain ⟨k, f⟩ := weight_inverse_exists σ i
        have := double_poly_map k
        rw [weight_dot_product_negation f, weight_dot_product_negation f, ← dotProduct_neg] at this
        rw [show H.wt j = H.wt i from e]
        exact ⟨q, by omega⟩)
      fun c => ⟨root_elem_in_group_G p q trivial, by
        rw [map_x_component _ γ.two, (residue_eq_zero_iff _).2 c, x_at_zero_is_one]; exact diagonal_mem (zero_mem _) _⟩) hy) hg
  obtain ⟨f, t, t1, rfl⟩ := r2 s a2
  have a_le_t_minus_invR_times_J_with_Q : t * y ∈ e7_structure H R Λ ν := mul_mem ⟨torus_in_group_G t1, map_matrix_preserves_congruence_root_group_frobenius _ (torus_le_unipotent_submonoid (differential_matrix_data ν) t1).2⟩ a3
  obtain ⟨c1, w, c2, ω, abs_le_one_cases, main_result_step_three⟩ := r1 f
  obtain ⟨μ', d1⟩ := dual_rep w.symm μ
  by_cases h : ∃ i, H.wt i ∈ tower_10_pow_100 Λ ν 0 ∧ H.wt i ⬝ᵥ μ' ≤ 0
  · obtain ⟨i, h1, h2⟩ := h
    obtain ⟨u1, bound_iterated, k_leq_R_bound⟩ : ∃ y ∈ p_adic_field_data H Λ ⊤ μ', u * r f = r f * y :=
      induction_on_U (P := fun u => ∃ y ∈ p_adic_field_data H Λ ⊤ μ', u * r f = r f * y) ⟨1, one_mem _, by simp⟩ (fun i p q a _ =>
        let ⟨_, _, e1, _, g_inverse_lipschitz, eventually_property_c_at_top⟩ := c2.pass γ.tohypothesis_structure_nonzero_weights c1 p q.1
        ⟨_, x_mem_G_prime (A := ⊤) g_inverse_lipschitz (by rw [e1, d1]; exact q.2) trivial, eventually_property_c_at_top a⟩) (fun a b ⟨y, one_le_y_x, y2⟩ ⟨z, integer_matrix_one, total_scale⟩ =>
          ⟨y * z, mul_mem one_le_y_x integer_matrix_one, by rw [mul_assoc, total_scale, ← mul_assoc, y2, mul_assoc]⟩) a1
    obtain ⟨v, v1, v', v2, rfl⟩ := unipotent_factorization γ.tohypothesis_structure_nonzero_weights ν bound_iterated
    exact ⟨μ', v, v1, _, mul_mem (lo v2) a_le_t_minus_invR_times_J_with_Q, Or.inr ⟨f, i, h1, h2, by rw [← mul_assoc u, k_leq_R_bound]; simp only [mul_assoc]⟩⟩
  obtain ⟨ν', d2⟩ := dual_rep w.symm ν
  have d3 : ∀ v, w v ⬝ᵥ ν = v ⬝ᵥ ν' := fun v => by rw [← d2, w.symm_apply_apply]
  have matrix_right_inverse : ∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν → 0 ≤ H.wt i ⬝ᵥ ν' := fun i p q => by
    obtain ⟨j, e, -⟩ := c2.ex γ.tohypothesis_structure_nonzero_weights c1 i
    rw [← d3, ← e]
    exact double_poly_map j (by rw [e, ← d1, w.symm_apply_apply]; exact not_le.1 fun c => h ⟨i, ⟨p, q⟩, c⟩)
  obtain ⟨τ, e1, e2⟩ := refine (Λ := Λ) σ (ν + ν')
  have matrix_left_inverse : ∀ v, transcendence_setup_transcendence_approximation_main H τ Λ v → 0 ≤ v ⬝ᵥ ν' ∧ 0 ≤ v ⬝ᵥ ν := by
    rintro _ ⟨⟨i, rfl⟩, p, q⟩
    obtain ⟨j, e⟩ := weight_inverse_exists σ i
    have q_bracket_bound := e2 i q
    have pm_identity := matrix_right_inverse i p
    have ev_negation_identity := matrix_right_inverse j (wt_sum_zero_mem_of_mem e p)
    rw [weight_dot_product_negation e, weight_dot_product_negation e] at ev_negation_identity
    rw [dotProduct_add] at q_bracket_bound
    omega
  obtain rfl := σ.dot_product_determines_vector e1 (fun v p => (matrix_left_inverse v p).1) (fun v p => (matrix_left_inverse v p).2) abs_le_one_cases fun v => main_result_step_three v ▸ d3 v
  obtain ⟨v, v1, v', v2, rfl⟩ := unipotent_factorization γ.tohypothesis_structure_nonzero_weights ν a1
  exact ⟨μ, v, v1, _, mul_mem (lo v2) (mul_mem ⟨c1, map_matrix_preserves_congruence_root_group_frobenius _ fun a b c => c2 a b fun e => c (show (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0 by
    rw [sub_dotProduct, e, d3, sub_self])⟩ a_le_t_minus_invR_times_J_with_Q), Or.inl (by simp only [mul_assoc])⟩
end

end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
