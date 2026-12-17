module
public import Proofs.height_bound_auxiliary
public import Proofs.approximation_degree_bound
public import Proofs.valuation_approximation_bounds
public import Proofs.valuation_multiplicative

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.adelic_transcendence_setup
  lift_preserves_main_bound

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g p)
    (hg : g ≤ g') : bounded_height_number_field_structure g' p :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hb hg, he⟩

private theorem maps_to_val_eq {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [pointed_stalk_hom.val, h]

private theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {σ : Type} (ξ : σ → K)
    (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let xi_in_closure : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval xi_in_closure p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval xi_in_closure p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval xi_in_closure p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ xi_in_closure) = fun i => z.val (ξ i) := funext fun i => (maps_to_val_eq z (hξ i)).symm
  rw [maps_to_val_eq z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

private theorem pair_nonzero_component {P : Pair} {t : ℕ} {u : Fin t → P.K}
    {I : Fin P.n → Fin t} (h : P.determinant_ratio (u ∘ I) ≠ 0) (l : Fin P.n) : u (I l) ≠ 0 := by
  intro h0
  apply h
  unfold Pair.determinant_ratio
  refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
  simp [h0]

private theorem sup_of_max_is_max {ι : Type} [Finite ι] [Nonempty ι] (v : ι → ℝ) (b : ι)
    (hb : ∀ b', v b' ≤ v b) : ⨆ b', v b' = v b :=
  le_antisymm (ciSup_le hb) (le_ciSup (Finite.bddAbove_range v) b)

theorem lift_preserves_main_counting_bound : lift_preserves_main_bound := by
  classical
  intro G G' hL hS hC mem_v g P T m k N f hf hD h_witness_68 h_extra_hypothesis_4
  obtain ⟨t, ht, u, hu, hF⟩ := h_extra_hypothesis_4
  have hG := hL.1
  have hP := h_witness_68.1
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  have log_height_upper_bound_height_bounds_and_monotonicity : field_extension_data P T (G^[8] g) m k u f := main_approximation_conclusion_valuation_approximation_bounds_3 hG hS hD h_witness_68 ht hu
  obtain ⟨j₀, sieve_bound⟩ := P.proper
  have hn : P.n ≤ g := by
    have h1 := Fintype.card_le_of_injective T fun a b h => hind.injective (congrArg P.x h)
    simp only [Fintype.card_fin] at h1
    have h2 := hP.1
    have h3 := j₀.pos
    omega
  let e := (Fintype.equivFin {I : Fin P.n → Fin t // P.determinant_ratio (u ∘ I) ≠ 0}).symm
  have hcard : Fintype.card {I : Fin P.n → Fin t // P.determinant_ratio (u ∘ I) ≠ 0} ≤ t ^ P.n := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp
  obtain ⟨hnR, h_iso, h_thousand_le, h_iterate_bound_24, -⟩ := lift_iterate_chain_of_inequalities hL hn ht hcard
  have hτ : Fintype.card (alg_indep_from_pair P T hind).τ ≤ G (G^[8] g) := by
    change Fintype.card (Fin P.n) ≤ _
    have := log_height_upper_bound_height_bounds_and_monotonicity.card
    rw [Fintype.card_fin]
    omega
  obtain ⟨hfin, h_forall_q_2⟩ := hC (alg_indep_from_pair P T hind) (G (G^[8] g)) hτ
  change {c : P.K | bounded_dependence_with_constant (G (G^[8] g)) (P.x ∘ T) c}.Finite at hfin
  change {c : P.K | bounded_dependence_with_constant (G (G^[8] g)) (P.x ∘ T) c}.ncard ≤ G (G (G^[8] g)) at h_forall_q_2
  refine ⟨_, (G (G^[8] g)).factorial, fun a => u ∘ (e a).1, hfin.toFinset, hnR, ⟨?_, ?_⟩,
    fun i => hfin.mem_toFinset.2 (evaluation_divisibility_monotone (log_height_upper_bound_height_bounds_and_monotonicity.sec i).1 h_iterate_bound_24), Nat.factorial_pos _,
    fun a i => hu _, fun a => (e a).2, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact h_forall_q_2.trans h_iso
  · intro c hc
    exact evaluation_divisibility_monotone (hfin.mem_toFinset.1 hc) h_thousand_le
  intro F _ _ z h𝒢
  have hz : exponent_bound_membership (G (G^[8] g)) (P.x ∘ T) z := fun c hc => h𝒢 c (hfin.mem_toFinset.2 hc)
  have hxA : ∀ b, P.x b ∈ z.A := fun b => valuation_domain_membership z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.coord b).1
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    exact ⟨i, hi⟩
  have cons_le_sum_pairs := (val_inv_of_coefficients z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.sec i₀).1 (log_height_upper_bound_height_bounds_and_monotonicity.sec i₀).2 hi₀).2
  have hS : (G (G^[8] g)) ≤ (G (G^[8] g)).factorial := Nat.self_le_factorial _
  have hinf : ∀ w : InfinitePlace F, ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t),
      P.determinant_ratio (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      ∀ i, w (z.val (f i)) ≤ ((G (G^[8] g)).factorial : ℝ) *
        (w (z.val (P.x b)) ^ k * w (z.val (P.determinant_ratio (u ∘ I))) ^ m) := by
    intro w
    obtain ⟨b, I, hI, hb, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := main_inequality_valuation_approximation_bounds_3 hG mem_v hind hF log_height_upper_bound_height_bounds_and_monotonicity z hz w.1
    refine ⟨b, I, hI, hb, fun i => ?_⟩
    obtain ⟨N', nat_between_bounds, -, hN'⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure i
    exact infinite_place_bound_valuation_approximation_bounds_3 w hS nat_between_bounds
      (mul_nonneg (pow_nonneg (w.1.nonneg _) _) (pow_nonneg (w.1.nonneg _) _)) hN'
  have hfp : ∀ w : FinitePlace F, ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t),
      P.determinant_ratio (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      (∀ i, w (((G (G^[8] g)).factorial : ℕ) : F) * w (z.val (f i)) ≤
        w (z.val (P.x b)) ^ k * w (z.val (P.determinant_ratio (u ∘ I))) ^ m) ∧
      (w (((G (G^[8] g)).factorial : ℕ) : F) = 1 → ¬ chart_data_matrix_quadratic_forms.bad_finite_place_condition P (fun b => z.val (P.x b)) w →
        ∀ l, w (z.val (u (I l))) = 1) := by
    intro w
    by_cases h :
      w (((G (G^[8] g)).factorial : ℕ) : F) = 1 ∧ ¬ chart_data_matrix_quadratic_forms.bad_finite_place_condition P (fun b => z.val (P.x b)) w
    · obtain ⟨b, I, hI, hb, hU, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := main_valuation_bound_existence_valuation_approximation_bounds_3 hG mem_v hind hF log_height_upper_bound_height_bounds_and_monotonicity z hz w
        (fun N' h0 h1 => finite_place_factorial_one_implies_N_one w h.1 h0 h1) h.2
      exact ⟨b, I, hI, hb, fun i => by rw [h.1, one_mul]; exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure i, fun _ _ => hU⟩
    · obtain ⟨b, I, hI, hb, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := main_inequality_valuation_approximation_bounds_3 hG mem_v hind hF log_height_upper_bound_height_bounds_and_monotonicity z hz w.1
      refine ⟨b, I, hI, hb, fun i => ?_, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      obtain ⟨N', nat_between_bounds, h_natural_bound, hN'⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure i
      exact finite_place_factorial_bound w nat_between_bounds h_natural_bound (w.1.nonneg _) hN'
  choose vanishing_ideal_sum II hJI h_b_in_ideal hI using hinf
  choose scaled_basis_function germ_algebra_subalgebra h_gen_membership hbF h_norm_bound_5 u_ne_zero_2 using hfp
  refine ⟨fun h => cons_le_sum_pairs (by simpa using congrFun h i₀),
    fun a => (val_inv_of_coefficients z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.jac (e a).1 (e a).1).1 (log_height_upper_bound_height_bounds_and_monotonicity.jac (e a).1 (e a).1).2.1
      (e a).2).2,
    fun a i => (val_inv_of_coefficients z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.unit _).1 (log_height_upper_bound_height_bounds_and_monotonicity.unit _).2
      (pair_nonzero_component (e a).2 i)).2, ⟨j₀, ?_⟩,
    fun _ w => e.symm ⟨II w, hJI w⟩, fun _ w => e.symm ⟨germ_algebra_subalgebra w, h_gen_membership w⟩, ⟨?_, ?_, ?_⟩⟩
  · have group_convolution_form := log_height_upper_bound_height_bounds_and_monotonicity.form j₀ 0
    have h0 : aeval (fun i => P.x i / P.x 0) (P.g j₀) = aeval P.x (P.g j₀) := by simp [P.x_zero]
    rw [h0] at group_convolution_form
    rw [← valuation_commutes_with_aeval_algebraic_independence_derivations_2 z P.x hxA (P.g j₀)]
    exact (val_inv_of_coefficients z hG hz group_convolution_form.1 group_convolution_form.2 sieve_bound).2
  · intro w i
    have hsup : (⨆ b, w (z.val (P.x b))) = w (z.val (P.x (vanishing_ideal_sum w))) := sup_of_max_is_max _ _ (h_b_in_ideal w)
    simp only [Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsup, mul_assoc]
    exact hI w i
  · intro w i
    have hsup : (⨆ b, w (z.val (P.x b))) = w (z.val (P.x (scaled_basis_function w))) := sup_of_max_is_max _ _ (hbF w)
    simp only [Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsup]
    exact h_norm_bound_5 w i
  · intro w hR hM l i
    simp only [Equiv.apply_symm_apply, Function.comp_apply]
    exact u_ne_zero_2 w hR hM i

end bounded_height_framework.height_bound_counting_lift
