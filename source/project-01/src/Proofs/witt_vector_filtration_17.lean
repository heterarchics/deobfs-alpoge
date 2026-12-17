import Proofs.witt_vector_filtration_6
import Proofs.valuation_filtered_ring

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V

section h_section_52
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {κ S : Type} [CommRing S] [Algebra K S]

omit [CharP K p] in
variable (p K) in
private def filtered_submodule_witt_vector_valuation_filtration_3 (n : ℕ) (r : κ → WittVector p S) (w : ℝ) : Submodule K S :=
  (weight_eq_submodule p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

omit [CharP K p] in
private theorem filtered_submodule_product_bound_witt_vector_valuation_filtration_3 (n : ℕ) (r : κ → WittVector p S) (w w' : ℝ) :
    filtered_submodule_witt_vector_valuation_filtration_3 p K n r w * filtered_submodule_witt_vector_valuation_filtration_3 p K n r w' ≤ filtered_submodule_witt_vector_valuation_filtration_3 p K n r (w + w') := by
  rw [Submodule.mul_le]
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  exact ⟨P * Q, mul_mem_valuation_set_graded_ideal_witt_constructions_4 hP hQ, by simp⟩

private theorem one_in_trivial_filtration (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (n : ℕ) (r : κ → WittVector p S) (u : WittVector p S) :
    (1 : S) ∈ filtered_submodule_witt_vector_valuation_filtration_3 p K n r 0 * abelian_variety_data.witt_filter_submodule p K n (fun _ : Unit => u) 0 := by
  rw [← mul_one (1 : S)]
  refine Submodule.mul_mem_mul ⟨1, ?_, by simp⟩ (hL p K n Unit S fun _ => u).2.1
  rw [← MvPolynomial.C_1]
  exact bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.constant_in_valuation_module 1 1

private theorem filtration_product_closure_witt_vector_valuation_filtration_3 (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (n : ℕ) (r : κ → WittVector p S) (u : WittVector p S)
    {w w' : ℝ} {s t : S} (hs : s ∈ filtered_submodule_witt_vector_valuation_filtration_3 p K n r w * abelian_variety_data.witt_filter_submodule p K n (fun _ : Unit => u) w)
    (ht : t ∈ filtered_submodule_witt_vector_valuation_filtration_3 p K n r w' * abelian_variety_data.witt_filter_submodule p K n (fun _ : Unit => u) w') :
    s * t ∈ filtered_submodule_witt_vector_valuation_filtration_3 p K n r (w + w') * abelian_variety_data.witt_filter_submodule p K n (fun _ : Unit => u) (w + w') := by
  have h := Submodule.mul_mem_mul hs ht
  rw [mul_mul_mul_comm] at h
  refine mul_le_mul' (filtered_submodule_product_bound_witt_vector_valuation_filtration_3 n r w w') ?_ h
  rw [Submodule.mul_le]
  intro y hy z hz
  exact (hL p K n Unit S fun _ => u).2.2.1 w w' y z hy hz

private theorem filtration_power_closure (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (n : ℕ) (r : κ → WittVector p S) (u : WittVector p S)
    {w : ℝ} {s : S} (hs : s ∈ filtered_submodule_witt_vector_valuation_filtration_3 p K n r w * abelian_variety_data.witt_filter_submodule p K n (fun _ : Unit => u) w) (e : ℕ) :
    s ^ e ∈ filtered_submodule_witt_vector_valuation_filtration_3 p K n r (e * w) * abelian_variety_data.witt_filter_submodule p K n (fun _ : Unit => u) (e * w) := by
  induction e with
  | zero => simpa using one_in_trivial_filtration hL n r u
  | succ e ih =>
    rw [pow_succ]
    have h := filtration_product_closure_witt_vector_valuation_filtration_3 hL n r u ih hs
    rwa [show (e : ℝ) * w + w = ((e + 1 : ℕ) : ℝ) * w by push_cast; ring] at h

omit [CharP K p] in
private theorem coeff_product_eval_identity (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {m j : ℕ} (hj : j ≤ m) :
    (r i * u).coeff j = MvPolynomial.eval₂Hom (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((teichm_ller_lift p (fun _ : κ => m + 1) (height_bound_implications.ratio_in_submodule.local_chart_data_theta_series_lie_algebra K (m + 1) Unit) i *
        WittVector.map MvPolynomial.C (teichm_ller_lift p (fun _ : Unit => m + 1) K ())).coeff j) := by
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (teichm_ller_lift p (fun _ : κ => m + 1) (height_bound_implications.ratio_in_submodule.local_chart_data_theta_series_lie_algebra K (m + 1) Unit) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    simp only [teichm_ller_lift, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.eval₂Hom_X' (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2) (⟨(i, k), hk'⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1)).symm
  have hU : ∀ k ≤ m, u.coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (WittVector.map MvPolynomial.C (teichm_ller_lift p (fun _ : Unit => m + 1) K ()))).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.eval₂Hom_C]
    simp only [teichm_ller_lift, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.aeval_X (R := K) (fun v : tree_node_tree_pullback_submodule (fun _ : Unit => m + 1) => u.coeff v.1.2)
      (⟨((), k), hk'⟩ : tree_node_tree_pullback_submodule fun _ : Unit => m + 1)).symm
  rw [← WittVector.map_coeff, map_mul]
  refine valuation_weight_filtration.witt_truncate_eq_iff.1 ?_ j hj
  rw [map_mul, map_mul, valuation_weight_filtration.witt_truncate_eq_iff.2 hY, valuation_weight_filtration.witt_truncate_eq_iff.2 hU]

omit [CharP K p] in
private theorem norm_ball_product_coeff {n : ℕ} (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {j : ℕ} (hj : j < n) :
    (r i * u).coeff j ∈ filtered_submodule_witt_vector_valuation_filtration_3 p K n r ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) *
      abelian_variety_data.witt_filter_submodule p K n (fun _ : Unit => u) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have morphism_evaluation_at_points : ∀ k < m + 1, (teichm_ller_lift p (fun _ : Unit => m + 1) K ()).coeff k ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (1 * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1))) := by
    intro k hk
    simp only [teichm_ller_lift, WittVector.coeff_mk, hk, ↓reduceDIte]
    refine mem_closed_sublevel_iff.2 fun a ha => le_of_eq ?_
    rw [mem_valuation_set_iff_val_eq.1 (bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.variable_in_valuation_module (p := p) (K := K) _) a ha]
    simp only [adjugate_times_eval]
    ring
  have h1 := (bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.filtration_bound_uniform_weight (p := p) (K := K) (dep := fun _ : Unit => m + 1) (κ := κ) (m + 1) m 1
    (1 * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.filtration_bound_witt_coeff_hypothesis m (tree_node_tree_pullback_submodule fun _ : κ => m + 1) 1 1 _ morphism_evaluation_at_points) j hj'
  have h2 := (bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.filtration_bound_level_one (p := p) (K := height_bound_implications.ratio_in_submodule.local_chart_data_theta_series_lie_algebra K (m + 1) Unit) (m + 1) m i).mul
    (bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.filtration_bound_witt_map (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1))
      (teichm_ller_lift p (fun _ : Unit => m + 1) K ())) j hj'
  have e1 : 1 * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.filtered_ring_witt_mem_iff_witt_vector_filtration_and_weighted_graded, e2] at h2
  have h_coeff_eq_13 := bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.coeffwise_valuation_membership_iff.1 h1
  rw [e1] at h_coeff_eq_13
  rw [coeff_product_eval_identity (K := K) r u i hj', MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine Submodule.mul_mem_mul_rev ⟨MvPolynomial.monomial a 1, mem_valuation_set_iff_val_eq.2 fun b hb => ?_, ?_⟩ ⟨_, h_coeff_eq_13 a, rfl⟩
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact mem_valuation_set_iff_val_eq.1 h2 a ha
  · change MvPolynomial.aeval (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (MvPolynomial.monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem eval_monomial_in_filter (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {n : ℕ} (r : κ → WittVector p S) (u : WittVector p S)
    (a : spanning_communicator_condition fun _ : κ => n) :
    ev K (fun _ : κ => n) (fun i => r i * u) (MvPolynomial.monomial a 1) ∈
      filtered_submodule_witt_vector_valuation_filtration_3 p K n r (degree_2 p 1 a) * abelian_variety_data.witt_filter_submodule p K n (fun _ : Unit => u) (degree_2 p 1 a) := by
  classical
  induction a using Finsupp.induction with
  | zero => simpa [degree_2] using one_in_trivial_filtration hL n r u
  | single_add v e f _ _ ih =>
    rw [← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial, map_mul]
    have ratio_le_sum_cross : ev K (fun _ : κ => n) (fun i => r i * u) (MvPolynomial.monomial (Finsupp.single v e) 1) =
        (r v.1.1 * u).coeff v.1.2 ^ e := by
      rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
      change MvPolynomial.aeval (fun v : tree_node_tree_pullback_submodule (fun _ : κ => n) => (r v.1.1 * u).coeff v.1.2) (MvPolynomial.X v) ^ e = _
      rw [MvPolynomial.aeval_X]
    have h := filtration_product_closure_witt_vector_valuation_filtration_3 hL n r u (filtration_power_closure hL n r u (norm_ball_product_coeff r u v.1.1 v.2) e) ih
    rw [ratio_le_sum_cross]
    have hd : degree_2 p 1 (Finsupp.single v e + f) = e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) + degree_2 p 1 f := by
      simp [degree_2, Finsupp.weight_single, adjugate_times_eval]
    rwa [hd]

end h_section_52

theorem filtration_norm_inequality (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η κ S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (r : κ → WittVector p S) (u : WittVector p S)
    {c : ℕ} (hu : abelian_variety_data.derivation_in_unit_ball p K n x c u) (k : ℕ) :
    eigenform_submodule_witt_vector_valuation_filtration_3 p K n k (fun i => r i * u) ≤ eigenform_submodule_witt_vector_valuation_filtration_3 p K n k r * abelian_variety_data.witt_filter_submodule p K n x ((c * k : ℕ) : ℝ) := by
  classical
  have hB : ∀ d : ℝ, d ≤ k →
      abelian_variety_data.witt_filter_submodule p K n (fun _ : Unit => u) d ≤ abelian_variety_data.witt_filter_submodule p K n x ((c * k : ℕ) : ℝ) := by
    intro d hd
    refine ((hL p K n Unit S fun _ => u).1 hd).trans ?_
    have h := (hL p K n η S x).2.2.2.2.2.2.2 Unit (fun _ => u) c k fun _ => hu
    simpa [Nat.cast_mul] using h
  have hA : ∀ d : ℝ, 1 ≤ d → d ≤ k → filtered_submodule_witt_vector_valuation_filtration_3 p K n r d ≤ eigenform_submodule_witt_vector_valuation_filtration_3 p K n k r := by
    intro d h1 h2
    refine Submodule.map_mono fun P hP => ⟨mem_closed_superlevel_iff.2 fun a ha => ?_, mem_closed_sublevel_iff.2 fun a ha => ?_⟩
    · rw [mem_valuation_set_iff_val_eq.1 hP a ha]; exact h1
    · rw [mem_valuation_set_iff_val_eq.1 hP a ha]; exact h2
  rintro _ ⟨P, hP, rfl⟩
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : MvPolynomial.monomial a (P.coeff a) = P.coeff a • MvPolynomial.monomial a (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  have imaginary_part_inequality := mem_closed_superlevel_iff.1 hP.1 a ha
  have main_implication_one_holds_number_theoretic_transfer := mem_closed_sublevel_iff.1 hP.2 a ha
  exact Submodule.smul_mem _ _ (mul_le_mul' (hA _ imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer) (hB _ main_implication_one_holds_number_theoretic_transfer) (eval_monomial_in_filter hL r u a))


end bounded_height_framework_2.witt_vector_valuation_filtration
