module

public import Proofs.teichmuller_lift_construction
public import Proofs.affine_witt_fiber_weight
public import Proofs.degree_shift_injectivity

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.graded_valuation_witt_vectors.mv_polynomial_weighted_filtration bounded_height_framework.V.graded_valuation_witt_vectors.Affine
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)

section elimination
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
private theorem eval_map_on_variable (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    map_stab p dep K (X l) = X (weighted_degree_support.app_bot h0 l) ^ p ^ (dep l - 1) := by
  rw [map_stab, aeval_X, ← weighted_degree_support.coeff_variable_eq_X (p := p) (weighted_degree_support.app_bot h0 l)]
  rfl

private theorem homogeneous_preimage_degree_one [Finite ι] (h1 : ∀ l, dep l = 1) {Q : computable_with_exp_bound K dep} {γ : ℝ}
    (hQ : Q ≠ 0) (hγ : Q ∈ weight_eq_submodule p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧
      map_stab p dep K h = Q := by
  have := Fintype.ofFinite ι
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := weighted_degree_support.equivariant_lift_exists (eval_map_on_variable (p := p) h0) (R := Q) fun b _ =>
    weighted_degree_support.up_surjective_onto_divisible (fun l l' hl => congrArg (fun w : tree_node_tree_pullback_submodule dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl
        (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have kernel_nonzero : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have total_coeff_degree : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← weighted_degree_support.weight_of_unit_exponent_embedding_image (p := p) h0]
    exact mem_valuation_set_iff_val_eq.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 kernel_nonzero
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, kernel_nonzero, fun b hb => ?_, total_coeff_degree a ha, hh⟩
  exact_mod_cast (total_coeff_degree b (mem_support_iff.2 hb)).trans (total_coeff_degree a ha).symm

private theorem degree_reduction_step_teichmuller_lift_construction [Finite ι] [DecidableEq ι] [CharP K p] [Infinite K] {l : ι}
    (hl : 2 ≤ dep l) {Q : computable_with_exp_bound K dep} {γ : ℝ} {N : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ weight_eq_submodule p dep K 1 γ)
    (hN : γ ≤ N) (hp : N < p) :
    ∃ (Q' : computable_with_exp_bound K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ weight_eq_submodule p _ K 1 γ' ∧
      γ' ≤ ((N + 1) * N : ℕ) ∧ alg_hom_eval_shifted p dep _ K Q' ∈ ideal_from_degree_bound p 2 Q := by
  have := Fintype.ofFinite ι
  let y : tree_node_tree_pullback_submodule dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, h_symplectic, hle₁, obtain_extra, hs₁⟩ :=
    ideal_membership_reduction hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := degree_reduction_step_graded_ideal_witt_constructions_2 hy hy0 hQ₁ h_symplectic hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := weighted_degree_support.weighted_homogeneous_degree_nonneg hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact membership_level_subadditivity obtain_extra hD'

end elimination

private theorem bounded_degree_polynomial_existence_teichmuller_lift_construction (S N : ℕ) (p : ℕ) [Fact p.Prime] (hp : (N + 1) ^ 2 ^ S < p)
    (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] (dep : ι → ℕ)
    (Q : computable_with_exp_bound K dep) (γ : ℝ) (h0 : ∀ l, 1 ≤ dep l) (hS : ∑ l, (dep l - 1) ≤ S) (hQ : Q ≠ 0)
    (hγ : Q ∈ weight_eq_submodule p dep K 1 γ) (hN : γ ≤ N) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ (N + 1) ^ 2 ^ S ∧
      map_stab p dep K h ∈ ideal_from_degree_bound p (2 * S) Q := by
  classical
  induction S generalizing N dep Q γ with
  | zero =>
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_delta_le_gamma, rfl⟩ := homogeneous_preimage_degree_one h1 hQ hγ
    refine ⟨h, δ, hh, hδ, ?_, weighted_degree_support.mem_weighted_homogeneous_self (by positivity) _⟩
    have : δ ≤ N := Nat.cast_le.1 (h_delta_le_gamma.trans_le hN)
    simp only [pow_zero, pow_one]
    omega
  | succ S ih =>
    have h_factorial_bound_2 : N + 1 ≤ (N + 1) ^ 2 ^ (S + 1) := Nat.le_self_pow (by positivity) _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_delta_le_gamma, rfl⟩ := homogeneous_preimage_degree_one h1 hQ hγ
      have : δ ≤ N := Nat.cast_le.1 (h_delta_le_gamma.trans_le hN)
      exact ⟨h, δ, hh, hδ, by omega, weighted_degree_support.mem_weighted_homogeneous_self (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have linear_le_tower : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := degree_reduction_step_teichmuller_lift_construction linear_le_tower hQ hγ hN (by omega)
    obtain ⟨hle, k_nonneg, hS'⟩ := weighted_degree_support.decrease_exponent_preserves_bounds h0 linear_le_tower hS
    have reduce_polynomial_identity_to_S : ((N + 1) * N + 1) ^ 2 ^ S ≤ (N + 1) ^ 2 ^ (S + 1) := by
      rw [pow_succ', pow_mul]
      exact Nat.pow_le_pow_left (by rw [sq]; nlinarith [Nat.zero_le N]) _
    obtain ⟨h, δ, hh, hδ, height_discriminant, hb⟩ :=
      ih ((N + 1) * N) (reduce_polynomial_identity_to_S.trans_lt hp) _ Q' γ' k_nonneg hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, height_discriminant.trans reduce_polynomial_identity_to_S, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← frobenius_lift_composes_with_algebra_map hle k_nonneg h, h2]
    exact membership_level_subadditivity hD (frobenius_lift_preserves_filtration hle hb)

private theorem iterate_three_le_iterated {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : G^[3] b ≤ iterated_99_composition G b := by
  have fiber_product_construction : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 x
    change x ≤ G x
    omega
  have hmono := Function.monotone_iterate_of_id_le fiber_product_construction
  refine hmono ?_ b
  have h1 : G^[1] b ≤ G^[99] b := hmono (by norm_num) b
  have h2 : 2 ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 := hG.2 b
  simp only [Function.iterate_one] at h1
  omega

private theorem iterate_three_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (s n k : ℕ) :
    (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) + 2 * (s + 1) * n ≤ G^[3] (s + n + k) := by
  set b := s + n + k
  set y := G b
  set z := G y
  have hy : (b + 2) ^ (b + 2) ≤ y := hG.2 b
  have hz : (y + 2) ^ (y + 2) ≤ z := hG.2 y
  have hw : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have hb2 : (b + 2) ^ 2 ≤ y := (Nat.pow_le_pow_right (by omega) (by omega)).trans hy
  have hyz : 2 ^ y ≤ z := (Nat.pow_le_pow_left (by omega) _).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hz)
  have hy2 : (y + 2) ^ 2 ≤ z := (Nat.pow_le_pow_right (by omega) (by omega)).trans hz
  have hsq : ∀ u v, u ≤ b + 2 → v ≤ b + 2 → u * v ≤ y := fun u v hu boolean_component_weight =>
    (Nat.mul_le_mul hu boolean_component_weight).trans ((sq (b + 2)).symm.le.trans hb2)
  have hS : (s + 1) * (n - 1) ≤ y := hsq _ _ (by omega) (by omega)
  have hN : n * k ≤ y := hsq _ _ (by omega) (by omega)
  have hsn : (s + 1) * n ≤ y := hsq _ _ (by omega) (by omega)
  have house_pow_le_pow_house : (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) ≤ (z + 1) ^ z :=
    (Nat.pow_le_pow_left (by nlinarith) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.pow_le_pow_right (by omega) hS).trans hyz))
  have size_lower_bound : 2 * (s + 1) * n ≤ z := by
    have h1 : 2 * (s + 1) * n = 2 * ((s + 1) * n) := by ring
    have h2 : 2 * y ≤ (y + 2) ^ 2 := by nlinarith
    omega
  have hlast : (z + 1) ^ z + z ≤ (z + 2) ^ (z + 2) := by
    have h1 : (z + 1) ^ z ≤ (z + 2) ^ z := Nat.pow_le_pow_left (by omega) _
    have h2 : 1 ≤ (z + 2) ^ z := Nat.one_le_pow _ _ (by omega)
    calc (z + 1) ^ z + z ≤ (z + 2) ^ z + (z + 2) ^ z * z :=
          add_le_add h1 (Nat.le_mul_of_pos_left z h2)
      _ = (z + 2) ^ z * (z + 1) := by ring
      _ ≤ (z + 2) ^ z * (z + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (z + 2) ^ (z + 2) := by ring
  exact (show _ ≤ (z + 2) ^ (z + 2) by omega).trans hw

theorem base_case_preserves_polynomial_decomposition : hilbert_nullstellensatz_growth := by
  intro clear G G' hG s n k hn
  have cone_satisfaction : good_function_structure_probabilistic_independence_bounds G := hG.1
  set κ := (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1))
  refine ⟨κ + 2 * (s + 1) * n, (iterate_three_lower_bound cone_satisfaction s n k).trans
    ((iterate_three_le_iterated cone_satisfaction _).trans (hG.2 _)), fun p _ hp K _ _ _ Q h_log_height_nonneg_2 h_top_le_preimage => ?_⟩
  classical
  obtain ⟨Qs, nonvanishing, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := clear p K (Fin s) n k Q hn h_top_le_preimage
  have h_alg_indep_ext : ev K _ (affine_embedding_option_fin p K s n) Qs = Q := by
    have h1 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (witt_mv_polynomial K n (Fin s)) 1 (teichm_ller_lift p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, ev_teichmuller_id] at h1
    exact h1
  have h_qs_ne_zero : Qs ≠ 0 := fun h => h_log_height_nonneg_2 (by rw [← h_alg_indep_ext, h, map_zero])
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hhom, height_discriminant, h_mem_ideal_2⟩ := bounded_degree_polynomial_existence_teichmuller_lift_construction ((s + 1) * (n - 1)) (n * k) p
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ)
    (fun _ => hn) (by simp) h_qs_ne_zero nonvanishing le_rfl
  have h_deformation := filtration_membership_span_decomposition nonvanishing (algebra_map_homogeneous_degree_bound (fun _ => hn) hhom) h_mem_ideal_2
  obtain ⟨T, hT⟩ : ∃ T : Set (witt_mv_polynomial K n (Fin s)), T = {x | ∃ J : grid_index_type fun _ : Fin s => n,
      dual_vector_sum_formula p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} :=
    ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : grid_index_type fun _ : Option (Fin s) => n, dual_vector_sum_formula p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (affine_embedding_option_fin p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : dual_vector_sum_formula p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := weight_bound_from_coeff (p := p) hn hI'
    obtain ⟨t, c, exp_nilpotent_intertiner, hc⟩ := derivation_expansion_with_filtration (k := k)
      (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1) (Nat.succ_pos _) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat I
      (by push_cast at hw ⊢; linarith)
    rw [map_mul, exp_nilpotent_intertiner, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_extra_13 : c J = 0
    · rw [h_extra_13, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J h_extra_13
    have hA' : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (κ : ℝ) :=
      mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hA a ha).trans (by exact_mod_cast height_discriminant)
    have h1 : c J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) :=
      mem_filtration_from_weight_bound hn hcF (hJI.trans hw)
    have h2 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 (ev_preserves_filtration_level_affine_witt_filtration_2 hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (coeff_bound_from_weight hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (affine_embedding_option_fin p K s n) A,
      mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (affine_embedding_option_fin p K s n) (map_stab p (fun _ : Option (Fin s) => n) K h) ∈
      Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (affine_embedding_option_fin p K s n)).toLinearMap)).2 ?_ h_deformation
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [ev_commutes_with_restriction hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : grid_index_type fun _ : Fin s => n, dual_vector_sum_formula p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : witt_mv_polynomial K n (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J left_kernel_of_one_minus_eps A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, specialized_aeval K s h, restriction_nonzero_on_homogeneous hhom height_bound_with_discriminant_height_and_lattice_definitions,
    (restriction_total_degree_bound hhom).trans (height_discriminant.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨left_kernel_of_one_minus_eps i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
