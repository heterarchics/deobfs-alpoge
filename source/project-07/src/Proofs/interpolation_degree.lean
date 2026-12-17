module
public import Proofs.schwarz_lemma_wronskian_bound
public import Proofs.valuation_discriminant
public import Proofs.fast_growing_iterate_bounds
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.adjugate_derivation_axiom_system
open NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.main_implication_framework bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2
  bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.adelic_transcendence_setup.weighted_family.valuation_and_tau_fundamental
open Fintype (card)

namespace main_axiom_conjunction

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift h hb, he⟩

theorem interpolation_degree_monotone {e e' : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : valuation_data_diophantine_approximation_framework_2 K F} (h : e ≤ e')
    (hz : exponent_bound_membership e' y z) : exponent_bound_membership e y z :=
  fun f hf => hz f (approximation_monotone_in_degree_approximation_ring_operations h hf)

theorem succ_at_zero {τ K : Type} [CommRing K] (y : τ → K) : bounded_dependence_with_constant 1 y 0 :=
  ⟨X none, X_ne_zero _, polynomial_l1_norm_height.X_var _, by simp⟩

theorem succ_at_one {τ K : Type} [CommRing K] (y : τ → K) : bounded_dependence_with_constant 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_,
    polynomial_l1_norm_height.add_height_succ (polynomial_l1_norm_height.X_var _) (polynomial_l1_norm_height.int_coeff_bounded (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
  simp at this

theorem interpolation_ring_hom_equiv {τ K L : Type} [CommRing K] [CommRing L] (ι : K →+* L) (hι : Function.Injective ι)
    {y : τ → K} {x : K} {g : ℕ} : bounded_dependence_with_constant g (ι ∘ y) (ι x) ↔ bounded_dependence_with_constant g y x := by
  have key : ∀ H : MvPolynomial (Option τ) ℤ,
      aeval (fun o : Option τ => o.elim (ι x) (ι ∘ y)) H = ι (aeval (fun o : Option τ => o.elim x y) H) := by
    intro H
    have h_sum_elim_eq : (fun o : Option τ => o.elim (ι x) (ι ∘ y)) = ι ∘ fun o : Option τ => o.elim x y := by
      funext o
      cases o <;> rfl
    rw [h_sum_elim_eq, aeval_def, aeval_def, eval₂_comp_left,
      show ι.comp (algebraMap ℤ K) = algebraMap ℤ L from RingHom.ext_int _ _]
  constructor
  · rintro ⟨H, hH, hb, he⟩
    exact ⟨H, hH, hb, hι (by rw [← key, map_zero]; exact he)⟩
  · rintro ⟨H, hH, hb, he⟩
    exact ⟨H, hH, hb, by rw [key, he, map_zero]⟩

theorem interpolated_element_is_algebraic {K ι : Type} [Field K] [CharZero K] {g : ℕ} {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {a : K} (ha : bounded_dependence_with_constant g y a) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_alg_indep_apply, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have is_unit_preserved_under_ring_map : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact h_alg_indep_apply (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using is_unit_preserved_under_ring_map))

theorem gen_image_under_algebra_map {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] (w : ι → K)
    {x : L} (hx : x ∈ gen (algebraMap K L ∘ w)) : ∃ f ∈ gen w, algebraMap K L f = x := by
  have is_unit_preserved_under_ring_map : gen (algebraMap K L ∘ w) = (gen w).map (IsScalarTower.toAlgHom ℚ K L) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  rw [is_unit_preserved_under_ring_map] at hx
  obtain ⟨f, hf, rfl⟩ := (IntermediateField.mem_map _).mp hx
  exact ⟨f, hf, rfl⟩

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  calc z.val (a * b) = z.φ (⟨a, ha⟩ * ⟨b, hb⟩) := val_coe_eq_phi z (⟨a, ha⟩ * ⟨b, hb⟩)
    _ = z.φ ⟨a, ha⟩ * z.φ ⟨b, hb⟩ := map_mul _ _ _
    _ = z.val a * z.val b := by rw [← val_coe_eq_phi, ← val_coe_eq_phi]

theorem jacobian_nonvanishing_under_valuation {K₁ F : Type} [Field K₁] [CharZero K₁] [Field F] {s : ℕ} (D : Fin s → Derivation ℚ K₁ K₁)
    (t : Fin s → K₁) (h_matrix_identity_2 : ∀ a i, D a (t i) = if a = i then 1 else 0) (ht : ∀ i, t i ≠ 0) (z : valuation_data_diophantine_approximation_framework_2 K₁ F)
    (hA : ∀ i, t i ∈ z.A ∧ (t i)⁻¹ ∈ z.A) : wronskian_determinant_diophantine_approximation_framework_2_2 D t ≠ 0 ∧ z.val (wronskian_determinant_diophantine_approximation_framework_2_2 D t) ≠ 0 := by
  have left_kernel_of_one_minus_eps : wronskian_determinant_diophantine_approximation_framework_2_2 D t = ∏ i, (t i)⁻¹ := by
    unfold wronskian_determinant_diophantine_approximation_framework_2_2
    have hM : (Matrix.of fun a i => D a (t i) / t i) = Matrix.diagonal fun i => (t i)⁻¹ := by
      ext a i
      by_cases h : a = i
      · subst h
        simp [h_matrix_identity_2]
      · simp [h_matrix_identity_2, h]
    rw [hM, Matrix.det_diagonal]
  have hP : ∏ i, (t i)⁻¹ ∈ z.A := prod_mem fun i _ => (hA i).2
  have hQ : ∏ i, t i ∈ z.A := prod_mem fun i _ => (hA i).1
  have h1 : (∏ i, (t i)⁻¹) * ∏ i, t i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (ht i)
  refine ⟨by rw [left_kernel_of_one_minus_eps]; exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (ht i), fun h0 => ?_⟩
  have boolean_component_weight := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hP hQ
  rw [h1, ← left_kernel_of_one_minus_eps, h0, zero_mul, val_coe_eq_phi z 1 |>.trans (map_one _) |> fun h => (show z.val 1 = 1 from h)] at boolean_component_weight
  exact one_ne_zero boolean_component_weight

end main_axiom_conjunction

open main_axiom_conjunction

theorem main_axiom_conjunction_holds : main_axiom_conjunction := by
  classical
  intro h_subalgebra_le main_result_ref h_smooth_perturbation hBA hPR _ orbit_separation effective_transfer_property_holds G G' h_inj_result hL hC hAB mem_v
  have hG : good_function_structure_probabilistic_independence_bounds G := h_inj_result.1
  have left_kernel_of_one_minus_eps : wronskian_height_bound G^[4] := h_smooth_perturbation G hG hL
  have h_dichotomy : schwarz_lemma_core_existence G^[12] G := hBA effective_transfer_property_holds G hG hL hC left_kernel_of_one_minus_eps
  have hPl : schwarz_lemma_algebraic_element_bound G^[12] G := hPR G hG hL hC mem_v (main_result_ref orbit_separation G (h_subalgebra_le G hAB)) left_kernel_of_one_minus_eps
  have hL' := hL
  unfold size_bound_class.entropy_admissibility at hL'
  obtain ⟨h_extra_19, -, -, -, -, -, -, h_etale_chart, -⟩ := hL'
  intro X g K₁ _ _ _ 𝒯 hX hO
  have hinj : Function.Injective (algebraMap X.K K₁) := (algebraMap X.K K₁).injective
  have hcard := hX.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have h_g_dominates : g ≤ G g := hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g
  let E : alg_indep_data_algebraic_independence_bounding := ⟨K₁, Fin X.m ⊕ Fin X.s, algebraMap X.K K₁ ∘ X.y,
    hX.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) hinj⟩
  let w : X.γ ⊕ Fin X.s → X.K := Sum.elim X.c X.T
  let c : X.γ ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ w
  have card_bound_5 : card E.τ ≤ g := by
    show card (Fin X.m ⊕ Fin X.s) ≤ g
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hs : X.s ≤ g := by omega
  have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation g c := by
    refine ⟨card_bound_5, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, ?_⟩
    rintro (j | i)
    · exact (interpolation_ring_hom_equiv _ hinj).2 (hX.size.1 j)
    · exact (interpolation_ring_hom_equiv _ hinj).2 (hX.size.2.2 i)
  have hD : ∀ a i, bounded_dependence_with_constant g E.y (𝒯.D a (E.y i)) := by
    intro a i
    have h2 : 2 ≤ g := by have := a.2; omega
    rcases i with k | i
    · have hmem : X.c (X.j k) ∈ 𝒯.κ := by
        rw [hO.1, hX.base]
        exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (E.y (Sum.inl k)) = 0 := 𝒯.vertical a _ hmem
      rw [h0]
      exact approximation_monotone_in_degree_approximation_ring_operations (by omega) (succ_at_zero _)
    · have h1 : 𝒯.D a (E.y (Sum.inr i)) = if a = i then 1 else 0 := by
        have := 𝒯.dual a i
        rw [hO.2] at this
        exact this
      rw [h1]
      split_ifs
      · exact approximation_monotone_in_degree_approximation_ring_operations h2 (succ_at_one _)
      · exact approximation_monotone_in_degree_approximation_ring_operations (by omega) (succ_at_zero _)
  let τ₀ : Fin X.s → K₁ := fun i => algebraMap X.K K₁ (X.T i)
  have hT : ∀ i, bounded_dependence_with_constant g E.y (τ₀ i) := fun i => (interpolation_ring_hom_equiv _ hinj).2 (hX.size.2.2 i)
  have h_tau0_nonneg : ∀ a, τ₀ a ∈ gen c ∧ bounded_dependence_with_constant (G g) E.y (τ₀ a) := fun a =>
    ⟨IntermediateField.subset_adjoin _ _ ⟨Sum.inr a, rfl⟩, approximation_monotone_in_degree_approximation_ring_operations h_g_dominates (hT a)⟩
  have tau_ne_zero_2 : ∀ i, τ₀ i ≠ 0 := fun i h =>
    hX.indep.ne_zero (Sum.inr i) (hinj (by rw [map_zero]; exact h))
  have tangent_delta_eq : ∀ a i, 𝒯.D a (τ₀ i) = if a = i then 1 else 0 := fun a i => by
    have := 𝒯.dual a i
    rw [hO.2] at this
    exact this
  let E₀ : alg_indep_data_algebraic_independence_bounding := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  obtain ⟨hfin, h_forall_q_2⟩ := hC E₀ (G g) (card_bound_5.trans h_g_dominates)
  let Φ : Finset X.K := hfin.toFinset.filter fun f => f ≠ 0 ∧ f ∈ gen w
  have h_mem_phi_iff : ∀ f, f ∈ Φ ↔ bounded_dependence_with_constant (G g) X.y f ∧ f ≠ 0 ∧ f ∈ gen w := by
    intro f
    simp only [Φ, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  let pre : K₁ → X.K := Function.invFun (algebraMap X.K K₁)
  have hpre : ∀ y ∈ gen c, algebraMap X.K K₁ (pre y) = y ∧ pre y ∈ gen w := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := gen_image_under_algebra_map w hy
    have h := Function.invFun_eq (f := algebraMap X.K K₁) ⟨f, rfl⟩
    have h' : pre (algebraMap X.K K₁ f) = f := hinj h
    exact ⟨h, by rw [h']; exact hf⟩
  have hN : (G^[12] g).factorial ≤ G' g := h_inj_result.le (hG.factorial_le_iterate_succ_iterate_growth_coefficient le_rfl) (by norm_num)
  have hG' : ∀ {i}, i ≤ 99 → G^[i] g ≤ G' g := fun hi => h_inj_result.le le_rfl hi
  refine ⟨Φ, (G^[12] g).factorial, Nat.factorial_pos _, hN, ⟨?_, fun f hf => ?_⟩, fun f hf => ((h_mem_phi_iff f).1 hf).2.1, ?_⟩
  · calc Φ.card ≤ hfin.toFinset.card := Finset.card_filter_le _ _
      _ = {f | bounded_dependence_with_constant (G g) E₀.y f}.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
      _ ≤ G (G g) := h_forall_q_2
      _ ≤ G' g := hG' (i := 2) (by norm_num)
  · exact approximation_monotone_in_degree_approximation_ring_operations (hG' (i := 1) (by norm_num)) ((h_mem_phi_iff f).1 hf).1
  intro F _ _ z hz x hx
  have exponent_bound_3 : exponent_bound_membership (G^[12] g) E.y z := interpolation_degree_monotone (hG' (by norm_num)) hz
  have gen_is_alg : IsAlgebraic (gen c) x := by
    have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ (gen c).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨k | i, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl (X.j k), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
    exact IsAlgebraic.tower_top_of_subalgebra_le hle (interpolated_element_is_algebraic E.indep hx)
  have hv₀ : z.val (wronskian_determinant_diophantine_approximation_framework_2_2 𝒯.D τ₀) ≠ 0 :=
    (jacobian_nonvanishing_under_valuation 𝒯.D τ₀ tangent_delta_eq tau_ne_zero_2 z fun i => ⟨hz _ (approximation_monotone_in_degree_approximation_ring_operations (hG' (i := 0) (by norm_num)) (hT i)),
      hz _ (approximation_monotone_in_degree_approximation_ring_operations (hG' (i := 1) (by norm_num)) (h_extra_19 E g _ _ (hT i) (hT i)).2.2.2.1)⟩).2
  have pos_log_bound : ∀ v : AbsoluteValue F ℝ, ∃ γ : Φ → F,
      (∀ a, z.val (𝒯.D a x / x) = ∑ φ : Φ, γ φ * z.val (𝒯.D a (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) ∧
      ∀ φ : Φ, γ φ = 0 ∨ ((∃ n : ℕ, 0 < n ∧ n ≤ G^[12] g ∧ v (n : F) * v (γ φ) ≤ defect_quantity v (G^[12] g)) ∧
        (IsNonarchimedean v → v ((G^[12] g).factorial : F) = 1 → v (z.val x) = 1 →
          v (z.val (algebraMap X.K K₁ φ)) ≠ 1 → v (γ φ) < 1)) := by
    intro v
    obtain ⟨τ, hτ, h_analytic_transcendence, h_v_tau_zero, h_w_lt_one⟩ := h_dichotomy E g X.s _ c 𝒯.D τ₀ bounded_submodule_family hs hD h_tau0_nonneg F z v exponent_bound_3 hv₀
    have hbound := fun b => hPl E g X.s _ c 𝒯.D τ b bounded_submodule_family hs hD hτ h_analytic_transcendence F z v exponent_bound_3 h_v_tau_zero (h_w_lt_one b) x gen_is_alg hx
    have h_tau_injective := tau_injective_when_discriminant_nonzero 𝒯.D τ h_analytic_transcendence
    have hΦ : ∀ b, pre (τ b) ∈ Φ := fun b => by
      obtain ⟨h1, h2⟩ := hpre _ (hτ b).1
      refine (h_mem_phi_iff _).2 ⟨(interpolation_ring_hom_equiv _ hinj).1 (by rw [h1]; exact (hτ b).2), fun h0 => ?_, h2⟩
      exact tau_nonzero_when_discriminant_nonzero 𝒯.D τ h_analytic_transcendence b (by rw [← h1, h0, map_zero])
    have h_good_tuple_3 : ∀ a, E.good_tuple_structure_truncated_gauge_approximation (G g) fun i => 𝒯.D a (E.y i) := fun a =>
      ⟨card_bound_5.trans h_g_dominates, card_bound_5.trans h_g_dominates, fun i => approximation_monotone_in_degree_approximation_ring_operations h_g_dominates (hD a i)⟩
    have log_height_bound_2 : ∀ a b, derivation_wronskian_ratio_adjugate_derivation_axiom_system 𝒯.D τ b x ∈ z.A ∧ 𝒯.D a (τ b) / τ b ∈ z.A := by
      intro a b
      constructor
      · have hu : ∀ a', bounded_dependence_with_constant (G g) E.y (Function.update τ b x a') := by
          intro a'
          by_cases h : a' = b
          · subst h
            rw [Function.update_self]
            exact approximation_monotone_in_degree_approximation_ring_operations h_g_dominates hx
          · rw [Function.update_of_ne h]
            exact (hτ a').2
        have hD' : ∀ a i, bounded_dependence_with_constant (G g) E.y (𝒯.D a (E.y i)) := fun a i => approximation_monotone_in_degree_approximation_ring_operations h_g_dominates (hD a i)
        have h1 := (left_kernel_of_one_minus_eps E (G g) X.s 𝒯.D (Function.update τ b x) (card_bound_5.trans h_g_dominates) (hs.trans h_g_dominates) hD' hu).1
        have h2 := (left_kernel_of_one_minus_eps E (G g) X.s 𝒯.D τ (card_bound_5.trans h_g_dominates) (hs.trans h_g_dominates) hD' fun a => (hτ a).2).2
        have h3 := (h_extra_19 E _ _ _ h1 h2).2.1
        refine hz _ (approximation_monotone_in_degree_approximation_ring_operations ?_ (by rw [derivation_wronskian_ratio_adjugate_derivation_axiom_system, div_eq_mul_inv]; exact h3))
        exact hG' (i := 6) (by norm_num)
      · have h1 : bounded_dependence_with_constant (G (G g)) E.y (𝒯.D a (τ b)) := h_etale_chart E (G g) (𝒯.D a) (τ b) (h_good_tuple_3 a) (hτ b).2
        have h2 : bounded_dependence_with_constant (G (G g)) E.y (τ b)⁻¹ := (h_extra_19 E _ _ _ (hτ b).2 (hτ b).2).2.2.2.1
        have h3 := (h_extra_19 E _ _ _ h1 h2).2.1
        refine hz _ (approximation_monotone_in_degree_approximation_ring_operations ?_ (by rw [div_eq_mul_inv]; exact h3))
        exact hG' (i := 3) (by norm_num)
    let ψ : Fin X.s → Φ := fun b => ⟨pre (τ b), hΦ b⟩
    have h_alg_map_eq : ∀ b, algebraMap X.K K₁ (ψ b) = τ b := fun b => (hpre _ (hτ b).1).1
    have hψ : Function.Injective ψ := by
      intro b b' h
      apply h_tau_injective
      rw [← h_alg_map_eq b, ← h_alg_map_eq b', h]
    let tuple_x : Fin X.s → F := fun b => z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system 𝒯.D τ b x)
    refine ⟨fun φ => ∑ b, if φ = ψ b then tuple_x b else 0, fun a => ?_, fun φ => ?_⟩
    · rw [differentient_quotient_expansion 𝒯.D τ x h_analytic_transcendence a, val_finite_sum_product z (fun b => wronskian_determinant_diophantine_approximation_framework_2_2 𝒯.D (Function.update τ b x) / wronskian_determinant_diophantine_approximation_framework_2_2 𝒯.D τ)
        (fun b => 𝒯.D a (τ b) / τ b) (fun b => (log_height_bound_2 a b).1) (fun b => (log_height_bound_2 a b).2)]
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, tuple_x, h_alg_map_eq b]
      rfl
    · by_cases h : ∃ b, φ = ψ b
      · obtain ⟨b, rfl⟩ := h
        right
        have hγ : (∑ b', if ψ b = ψ b' then tuple_x b' else 0) = tuple_x b := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'
            rw [ite_eq_right_iff]
            intro h'
            exact absurd (hψ h').symm hb'
          · simp
        beta_reduce
        rw [hγ, h_alg_map_eq b]
        exact ⟨(hbound b).1, fun hw hN1 hx1 hτ1 => (hbound b).2 hw hN1 hx1 hτ1⟩
      · left
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ite_eq_right_iff]
        intro h'
        exact absurd ⟨b, h'⟩ h
  refine ⟨fun v => ?_, fun v => ?_⟩
  ·
    obtain ⟨γ, hγ, hγ'⟩ := pos_log_bound v.1
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨⟨n, quadratic_form_real_part_nonnegativity, -, hn⟩, -⟩
    · show v.1 (γ φ) ≤ _
      rw [h0, map_zero]
      positivity
    · show v.1 (γ φ) ≤ _
      have v_none_eq_x : v.1 (n : F) = n := by
        show v (n : F) = n
        rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast quadratic_form_real_part_nonnegativity
      have hM1 : (1 : ℝ) ≤ (G^[12] g : ℕ) := by
        have := hG.sum_le_iterate_bound 12 g
        exact_mod_cast (show 1 ≤ G^[12] g by omega)
      have group_action_jet_smoothness : defect_quantity v.1 (G^[12] g) ≤ (G^[12] g : ℕ) := by
        unfold defect_quantity
        split_ifs
        · exact hM1
        · exact le_rfl
      have hfac : ((G^[12] g : ℕ) : ℝ) ≤ ((G^[12] g).factorial : ℕ) := by
        exact_mod_cast Nat.self_le_factorial _
      rw [v_none_eq_x] at hn
      calc v.1 (γ φ) ≤ n * v.1 (γ φ) := le_mul_of_one_le_left (v.1.nonneg _) hn1
        _ ≤ _ := hn.trans (group_action_jet_smoothness.trans hfac)
  ·
    have hw : IsNonarchimedean v.1 := fun a b => v.add_le a b
    obtain ⟨γ, hγ, hγ'⟩ := pos_log_bound v.1
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨⟨n, quadratic_form_real_part_nonnegativity, hnle, hn⟩, hstrict⟩
    · refine ⟨?_, fun _ _ => Or.inr ?_⟩
      · show v.1 (_ * γ φ) ≤ 1
        rw [h0, mul_zero, map_zero]
        exact zero_le_one
      · show v.1 (γ φ) < 1
        rw [h0, map_zero]
        exact zero_lt_one
    · have group_action_jet_smoothness : defect_quantity v.1 (G^[12] g) = 1 := by simp [defect_quantity, hw]
      obtain ⟨k, hk⟩ := Nat.dvd_factorial quadratic_form_real_part_nonnegativity hnle
      have h_factorial_bound_3 : v.1 ((G^[12] g).factorial : F)    ≤ v.1 (n : F) := by
        rw [hk, Nat.cast_mul, map_mul]
        exact mul_le_of_le_one_right (v.1.nonneg       _) (hw.apply_natCast_le_one (by simp) (by simp))
      refine ⟨?_, fun hN1 hx1 => ?_⟩
      · show v.1 (_ * γ φ) ≤ 1
        rw [map_mul]
        calc v.1 _ * v.1 (γ φ) ≤ v.1 (n : F) * v.1     (γ φ) := mul_le_mul_of_nonneg_right h_factorial_bound_3 (v.1.nonneg _)
          _ ≤ 1 := group_action_jet_smoothness ▸ hn
      · by_cases hf : v (z.val (algebraMap X.K K₁      φ)) = 1
        · exact Or.inl hf
        · exact Or.inr (hstrict hw hN1 hx1 hf)

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.adjugate_derivation_axiom_system
