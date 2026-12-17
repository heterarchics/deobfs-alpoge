import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



section section_start_21
open AlgebraicGeometry CategoryTheory Topology

lemma function_field_mul_regularity {X : Scheme.{0}} [IsIntegral X] {z : X} {f g : X.functionField}
    (hf : regular_and_invertible z f) (hg : regular_and_invertible z g) : regular_and_invertible z (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, Subring.mul_mem _ hf.2.1 hg.2.1, by
    rw [mul_inv]; exact Subring.mul_mem _ hf.2.2 hg.2.2⟩

lemma function_field_pow_regularity {X : Scheme.{0}} [IsIntegral X] {z : X} {f : X.functionField}
    (hf : regular_and_invertible z f) (n : ℕ) : regular_and_invertible z (f ^ n) :=
  ⟨pow_ne_zero _ hf.1, Subring.pow_mem _ hf.2.1 _, by
    rw [← inv_pow]; exact Subring.pow_mem _ hf.2.2 _⟩

lemma field_pow_division_identity {K : Type*} [Field K] {M m : ℕ} (hm : 0 < m) (hd : m ∣ M)
    (s c : K) :
    s ^ (M / m) / c ^ M = (s / c ^ m) ^ (M / m) := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hm, div_pow, pow_mul]

lemma field_div_pow_factorization {K : Type*} [Field K] (s a b : K) (m : ℕ) (ha : a / b ≠ 0) :
    s / b ^ m = s / a ^ m * (a / b) ^ m := by
  have h_smul_eq_2 : a ≠ 0 := (div_ne_zero_iff.mp ha).1
  rw [div_pow, div_mul_div_comm, mul_comm (a ^ m) _, mul_div_mul_right _ _ (pow_ne_zero _ h_smul_eq_2)]

theorem valuation_ring_axioms_imply_local_covering_regulation (hU : valuation_ring_axioms_integral_scheme) : local_covering_regulation := by
  intro X T _ _ π c O hc hg hO
  choose m hm V s hV hreg hunit using hg
  have normalized_ratio_eq_p : ∀ y, ∃ V' : T.Opens, V' ∈ T.affineOpens ∧ π y ∈ V' ∧ V' ≤ V y :=
    fun y =>
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens (hV y)
  choose V' h_v_prime term_dnovhy subspace_exists using normalized_ratio_eq_p
  have hnb : ∀ y, ∃ W : X.Opens, y ∈ W ∧ W ≤ O y ∧ W ≤ π ⁻¹ᵁ V' y ∧
      ∀ z ∈ W, regular_and_invertible z (s y / c z ^ m y) := by
    intro y
    obtain ⟨N, h_support_cast, is_open_n, h_19⟩ := mem_nhds_iff.mp (hc y)
    have hUo : IsOpen {z : X | regular_and_invertible z (s y / c y ^ m y)} :=
      ((hU X).1 (s y / c y ^ m y)).2.1
    refine ⟨⟨((O y : Set X) ∩ π ⁻¹' (V' y : Set T)) ∩
        (N ∩ {z | regular_and_invertible z (s y / c y ^ m y)}),
      ((O y).isOpen.inter ((V' y).isOpen.preimage π.continuous)).inter (is_open_n.inter hUo)⟩,
      ⟨⟨hO y, term_dnovhy y⟩, h_19, hunit y⟩, fun z hz => hz.1.1, fun z hz => hz.1.2, ?_⟩
    intro z hz
    have h1 : regular_and_invertible z (c y / c z) := h_support_cast hz.2.1
    rw [field_div_pow_factorization (s y) (c y) (c z) (m y) h1.1]
    exact function_field_mul_regularity hz.2.2 (function_field_pow_regularity h1 _)
  choose W hy_witness alg_map_in_oval hWV h_unique using hnb
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun y => (W y : Set X))
    (fun y => (W y).isOpen.mem_nhds (hy_witness y))
  have hdvd : ∀ y ∈ t, m y ∣ ∏ x ∈ t, m x := fun y hy => Finset.dvd_prod_of_mem m hy
  refine ⟨∏ x ∈ t, m x, Finset.prod_pos (fun y _ => hm y), t.card,
    fun i => W (t.equivFin.symm i), fun i => V' (t.equivFin.symm i),
    fun i => s (t.equivFin.symm i) ^ ((∏ x ∈ t, m x) / m (t.equivFin.symm i)), ?_, ?_⟩
  · refine eq_top_iff.mpr fun z _ => ?_
    have hz : z ∈ ⋃ x ∈ t, (W x : Set X) := by rw [ht]; trivial
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    simpa using hzx
  · intro i
    have hi := hdvd _ (t.equivFin.symm i).2
    refine ⟨⟨_, alg_map_in_oval _⟩, hWV _, h_v_prime _, fun z hz => ?_, fun z hz => ?_⟩
    · rw [field_pow_division_identity (hm _) hi]
      exact Subring.pow_mem _ (hreg _ z (subspace_exists _ hz)) _
    · rw [field_pow_division_identity (hm _) hi]
      exact function_field_pow_regularity (h_unique _ z hz) _

end section_start_21

theorem unconditional_prop_implication_chain_9 : implication_chain_three_hypotheses_local_covering := by
  intro _ hU
  exact valuation_ring_axioms_imply_local_covering_regulation hU

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
