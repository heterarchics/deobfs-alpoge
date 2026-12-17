import Proofs.local_height_descent_bounds
import Proofs.degree_bound_conclusions
import Proofs.bilinear_form_lattice_compat
import Proofs.step_map_height
import Proofs.bilinear_form_tower

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility matroid_structure_entropy_decomposition_determinant_4.Sub

namespace eisenstein_sum_bound

section Graph
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem sub_map_eq_map_from_rows (t : Matrix κ ι K) (Λ : M.Sub κ) :
    matrix_submodule_construction.section_agrees_on_neighborhood t Λ = (Λ.preimage_2 t).map (Matrix.fromRows (1 : Matrix ι ι K) t) := by
  refine sub_ext_submodule_lattice_operations fun x => ?_
  rw [matrix_submodule_construction.mem_affine_chart_iff]
  simp only [mem_map_iff_exists, mem_preimage_iff_x, matrix_toLin_fromRows, gl_rep_one]
  constructor
  · rintro ⟨hx, e⟩
    refine ⟨fun i => x (.inl i), e ▸ hx, ?_⟩
    funext j
    cases j with
    | inl i => rfl
    | inr k => exact congrFun e k
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩

end Graph

variable (A : masking_structure) (q : Nat.Primes) {n : A.X q}

theorem b_trivial_submodule_zero {ι : Type} [Fintype ι] (n : A.X q) : A.B.prime_eval_at_point q (⊥ : A.M.Sub ι) n = 0 := by
  rw [structure_tate_data.prime_eval_at_point, degree_bound_main_assembly.valuation_dimension_and_covering_bounds.lattice_map_transform_properties.lattice_map_bot_is_bot, ring_like_structure_on_relation.height_of_bot_is_zero n.pt.2]

theorem valuation_annihilator_element_zero {ι : Type} [Fintype ι] (hn : (A.filter_add_step q).atom_2 n = 0) : A.B.prime_eval_at_point q (⊤ : A.M.Sub ι) n = 0 := by
  have atom_2 : (A.filter_add_step q).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n.pt.1 = 0 := hn
  rw [structure_tate_data.prime_eval_at_point, degree_bound_main_assembly.valuation_dimension_and_covering_bounds.lattice_map_transform_properties.matrix_sub_top_eq_pow, ring_like_structure_on_relation.height_of_full_pow n.pt.2, atom_2, mul_zero]

theorem B_additive_on_sum {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X q) :
    A.B.prime_eval_at_point q (S.sum_submodule S' : A.M.Sub (ι ⊕ κ)) n = A.B.prime_eval_at_point q S n + A.B.prime_eval_at_point q S' n := by
  rw [structure_tate_data.prime_eval_at_point, A.B.sub_module_cond, ring_like_structure_on_relation.height_additive_on_join (A.B.approx_dual_basis q S).1 (A.B.approx_dual_basis q S').1 n.pt.2]
  rfl

theorem B_invariant_under_matrix_map {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) (n : A.X q) :
    A.B.prime_eval_at_point q (S.map (matrix_map_int_to_ring A.F t)) n = A.B.prime_eval_at_point q S n := by
  rw [structure_tate_data.prime_eval_at_point, degree_bound_main_theorems.step_map_height_bounds.step_map_matrix_commute A q h S, ring_like_structure_on_relation.height_invariant_under_invertible_map h (A.B.approx_dual_basis q S).1 n.pt.2]
  rfl

theorem B_invariant_under_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) (n : A.X q) : A.B.prime_eval_at_point q T n = A.B.prime_eval_at_point q S n := by
  classical
  have act : ∀ x : ι → A.M.W, multiplicative_action_instance A.M.W (equivalence_permutation_matrix A.F e) x = fun k => x (e.symm k) :=
    matrix_selection_composition e.symm _ (fun k => by simp [equivalence_permutation_matrix]) fun k i hi => by
      simp only [equivalence_permutation_matrix, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  have eq : T = S.map (matrix_map_int_to_ring A.F (equivalence_permutation_matrix ℤ e)) := by
    rw [change_ring_equiv_index]
    refine sub_ext_submodule_lattice_operations fun x => (h x).trans ?_
    constructor
    · exact fun hx => ⟨_, hx, by simp [act]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [act] using hy
  rw [eq, B_invariant_under_matrix_map A q (integer_permutation_matrix_inverse e)]

theorem B_empty_index_zero {ι : Type} [Fintype ι] [IsEmpty ι] (S : A.M.Sub ι) (n : A.X q) : A.B.prime_eval_at_point q S n = 0 := by
  have eq : S = ⊥ := sub_ext_submodule_lattice_operations fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S.1.zero_mem⟩
  rw [eq, b_trivial_submodule_zero]

theorem B_pi_decomposition {ι : Type} [Fintype ι] (n : A.X q) (J : Type) [Fintype J] :
    ∀ S : J → A.M.Sub ι, A.B.prime_eval_at_point q (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S : A.M.Sub (ι × J)) n = ∑ j, A.B.prime_eval_at_point q (S j) n := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ S : J → A.M.Sub ι, A.B.prime_eval_at_point q (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S : A.M.Sub (ι × J)) n = ∑ j, A.B.prime_eval_at_point q (S j) n)
    ?_ ?_ ?_ J
  · intro J J' _ e ih S
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _]
    refine B_invariant_under_equiv A q ((Equiv.refl ι).prodCongr e) _ (fun x => ?_) n
    rw [mem_sub_iSup, mem_sub_iSup]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S => (B_empty_index_zero A q _ n).trans Finset.sum_empty.symm
  · intro J _ ih S
    rw [Fintype.sum_option, ← ih, ← B_additive_on_sum]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine B_invariant_under_equiv A q e _ (fun x => ?_) n
    rw [mem_sub_iSup, mem_sub_sup, mem_sub_iSup, Option.forall]
    rfl

theorem B_sup_decomposition {ι : Type} [Fintype ι] (U : ι → A.M.Sub Unit) (n : A.X q) :
    A.B.prime_eval_at_point q (matrix_step_filtration_foundations.singletons_iInf U) n = ∑ j, A.B.prime_eval_at_point q (U j) n := by
  rw [← B_pi_decomposition A q n ι U]
  refine B_invariant_under_equiv A q (Equiv.uniqueProd ι Unit) _ (fun x => ?_) n
  rw [mem_sub_iSup, matrix_step_filtration_foundations.pi_mem_iff_forall]
  rfl

variable {A q} {k : ℕ} (E : A.B.bounded_matrix_family k)

theorem B_eisenstein_ideal_formula (hn : (A.filter_add_step q).atom_2 n = 0) :
    A.B.prime_eval_at_point q (matrix_submodule_construction.lam E.z E.R) n = ∑ v, (A.filter_add_step q).b (E.z v) n := by
  rw [matrix_submodule_construction.lam, B_sup_decomposition A q (fun i : matrix_submodule_construction.branch_cover_hypotheses_bundle E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ))),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [degree_bound_main_theorems.bilinear_form_sum_decomposition.b_decomposition_as_sum q (E.int v) hn,
    degree_bound_main_theorems.bilinear_form_sum_decomposition.sum_Ioc_eq_range_shift (E.R v) fun a => A.B.prime_eval_at_point q ((E.z v).step a) n, Finset.sum_range]

theorem lam_z_in : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (matrix_submodule_construction.lam E.z E.R) := by
  rw [matrix_submodule_construction.lam, matrix_step_filtration_foundations.singletons_iInf, ← Finset.inf_univ_eq_iInf]
  exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.finset_inf_mem _ fun i _ => ((E.fin i.1).2 _).comap _

theorem B_eisenstein_bound (hn : (A.filter_add_step q).atom_2 n = 0) {e : ℕ} (he : 2 * E.is_real_vector ≤ e) :
    ∑ v, (A.filter_add_step q).b (E.z v) n - (A.B.local_relation_at_prime q (matrix_submodule_construction.matrix_injection (matrix_submodule_construction.co E.parameterized_level_map E.R e))
      ((⊤ : A.M.Sub (Fin e)).sum_submodule (matrix_submodule_construction.lam E.z E.R))).toReal ≤ A.B.prime_eval_at_point q (E.atom_collection e) n := by
  classical
  set co := matrix_submodule_construction.co E.parameterized_level_map E.R e
  set Λ := matrix_submodule_construction.lam E.z E.R
  set S : A.M.Sub (Fin e ⊕ matrix_submodule_construction.branch_cover_hypotheses_bundle E.R) := (⊤ : A.M.Sub (Fin e)).sum_submodule Λ
  set t := matrix_submodule_construction.matrix_injection co
  have word : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S :=
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top _) (lam_z_in E)
  have fin : A.B.local_relation_at_prime q t S ≠ ∞ := degree_bound_main_theorems.padic_valuation_bound_per_level.bilinear_pairing_finite A q (A.dg.summable t S word)
  have hK : (A.filter_add_step q).T.is_admissible_sub ((A.B.conjugate_tau q S) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) := by
    rw [← degree_bound_main_assembly.valuation_dimension_and_covering_bounds.lattice_map_transform_properties.eq_inf_x]
    exact (A.B.approx_dual_basis q _).1
  have law := ring_like_structure_on_relation.height_bound_under_map_shift_lift_convexity t (A.B.approx_dual_basis q S).1 hK (A.B.approx_dual_basis q (S.map (matrix_map_int_to_ring A.F t))).1
    (degree_bound_main_assembly.valuation_dimension_and_covering_bounds.lattice_map_transform_properties.lattice_map_le_map_of_transformed A q t S) fin n.pt.2
  rw [← degree_bound_main_assembly.valuation_dimension_and_covering_bounds.lattice_map_transform_properties.eq_inf_x] at law
  change A.B.prime_eval_at_point q S n ≤ A.B.prime_eval_at_point q _ n + A.B.prime_eval_at_point q (S.map (matrix_map_int_to_ring A.F t)) n + (A.B.local_relation_at_prime q t S).toReal at law
  have g_S_bound : S.map (matrix_map_int_to_ring A.F t) = ⊤ := by
    rw [matrix_submodule_construction.map_commutes_with_adjugate]
    exact matrix_submodule_construction.top_map_preservation _ _ (matrix_submodule_construction.co_map_top_is_top E.tomatrix_step_function_data_structure E.cast E.one he)
  have split : Matrix.fromCols (1 : Matrix (Fin e) (Fin e) ℤ) (0 : Matrix (Fin e) (matrix_submodule_construction.branch_cover_hypotheses_bundle E.R) ℤ) *
      Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co = 1 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have cast : matrix_map_int_to_ring A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co) =
      Matrix.fromRows 1 (matrix_map_int_to_ring A.F co) := by
    ext (i | i) j <;> simp [matrix_map_int_to_ring, Matrix.one_apply]
  have ker : S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F t) ⊥ = (E.atom_collection e).map (matrix_map_int_to_ring A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co)) := by
    rw [matrix_submodule_construction.map_commutes_with_adjugate, cast, matrix_submodule_construction.decomposition_eval_eq_infimum E.tomatrix_step_function_data_structure E.cast E.one e]
    exact sub_map_eq_map_from_rows _ _
  rw [ker, B_invariant_under_matrix_map A q split, g_S_bound, valuation_annihilator_element_zero A q hn, add_zero] at law
  rw [B_additive_on_sum, valuation_annihilator_element_zero A q hn, zero_add, B_eisenstein_ideal_formula E hn] at law
  linarith

end eisenstein_sum_bound

open eisenstein_sum_bound in
theorem eisenstein_sum_bound_opaque : eisenstein_sum_bound := by
  intro A k E q n hn
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hneg : ∀ v, -A.dual_weighted_def q n (E.z v) = -A.D (E.z v) + Real.log q * (A.filter_add_step q).b (E.z v) n := fun v => by
    rw [masking_structure.dual_weighted_def]
    ring
  simp only [hneg, Finset.sum_add_distrib, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos E.is_real_vector with hR | hR
  · have mul_inv_cancel_3 : ∀ v, E.R v = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hR ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have hD : ∀ v, A.D (E.z v) = 0 := fun v => by
      have := degree_bound_main_assembly.degree_additivity_properties.derivative_as_step_sum A (E.z v) (E.int v)
      rw [mul_inv_cancel_3 v] at this
      simpa using this
    have hb : ∀ v, (A.filter_add_step q).b (E.z v) n = 0 := fun v => by
      have := degree_bound_main_theorems.bilinear_form_sum_decomposition.b_decomposition_as_sum q (E.int v) hn
      rw [mul_inv_cancel_3 v] at this
      simpa using this
    simp only [hD, hb, neg_zero, Finset.sum_const_zero, mul_zero, add_zero, hR, Nat.cast_zero]
    rw [local_height_with_log_weight, hR, mul_zero, degree_bound_main_assembly.degree_additivity_properties.degree_of_empty_index_is_zero, B_empty_index_zero A q]
    simp
  · have indicator_nnreal_module_map_teichmuller := degree_bound_main_assembly.degree_lower_bound_with_prime_correction_conclusion A E (2 * E.is_real_vector) {q} hR (by omega)
    rw [Finset.sum_singleton] at indicator_nnreal_module_map_teichmuller
    have twist := B_eisenstein_bound E hn (le_refl (2 * E.is_real_vector))
    have nonvanishing_log_representation := degree_bound_main_theorems.log_two_hr_nonneg_lemma.log_two_hr_nonneg E.H E.is_real_vector hR
    have hsq : 0 ≤ (E.is_real_vector : ℝ) ^ 2 := sq_nonneg _
    have tower_one_lower_bound := mul_nonneg hsq nonvanishing_log_representation
    have iterated_power_tower_bounded_height_finiteness := mul_le_mul_of_nonneg_left twist hL
    rw [local_height_with_log_weight]
    nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
