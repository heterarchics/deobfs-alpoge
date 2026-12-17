import Mathlib
import Proofs.analytic_ode_continuation

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

section Closure

variable {E : Type}

private def is_complex_function_ring (Q : (E → ℂ) → Prop) : Prop :=
  (∀ c : ℂ, Q fun _ => c) ∧ (∀ f g, Q f → Q g → Q fun w => f w + g w) ∧
    ∀ f g, Q f → Q g → Q fun w => f w * g w

private theorem is_complex_function_ring.sub_2 {Q : (E → ℂ) → Prop} (hQ : is_complex_function_ring Q) {f g : E → ℂ}
    (hf : Q f) (hg : Q g) : Q fun w => f w - g w := by
  have h := hQ.2.1 _ _ hf (hQ.2.2 _ _ (hQ.1 (-1)) hg)
  simpa [sub_eq_add_neg] using h

private theorem is_complex_function_ring.height_sum_le_bounded_arithmetic_instances_3 {Q : (E → ℂ) → Prop} (hQ : is_complex_function_ring Q) {ι : Type}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Q (f i)) : Q fun w => ∑ i ∈ s, f i w := by
  have h := Finset.sum_induction (s := s) f Q (fun a b ha hb => hQ.2.1 a b ha hb) (hQ.1 0)
    fun i _ => hf i
  convert h using 1
  funext w
  rw [Finset.sum_apply]

private theorem is_complex_function_ring.height_prod_le {Q : (E → ℂ) → Prop} (hQ : is_complex_function_ring Q) {ι : Type}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Q (f i)) : Q fun w => ∏ i ∈ s, f i w := by
  have h := Finset.prod_induction (s := s) f Q (fun a b ha hb => hQ.2.2 a b ha hb) (hQ.1 1)
    fun i _ => hf i
  convert h using 1
  funext w
  rw [Finset.prod_apply]

private theorem is_complex_function_ring.det {Q : (E → ℂ) → Prop} (hQ : is_complex_function_ring Q) {m : Type} [Fintype m]
    [DecidableEq m] (A : E → Matrix m m ℂ) (hA : ∀ i j, Q fun w => A w i j) :
    Q fun w => (A w).det := by
  simp_rw [Matrix.det_apply']
  exact hQ.height_sum_le_bounded_arithmetic_instances_3 Finset.univ
    (fun (σ : Equiv.Perm m) w => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A w (σ i) i)
    fun σ => hQ.2.2 _ _ (hQ.1 _) (hQ.height_prod_le Finset.univ (fun i w => A w (σ i) i) fun i => hA _ _)

private theorem is_complex_function_ring.analytic_family_adjugate_entry {Q : (E → ℂ) → Prop} (hQ : is_complex_function_ring Q) {m : Type}
    [Fintype m] [DecidableEq m] (A : E → Matrix m m ℂ) (hA : ∀ i j, Q fun w => A w i j)
    (i j : m) : Q fun w => (A w).adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine hQ.det (fun w => (A w).updateRow j (Pi.single i 1)) fun r c => ?_
  by_cases h : r = j
  · subst h
    simpa using hQ.1 ((Pi.single i (1 : ℂ) : m → ℂ) c)
  · simpa [Matrix.updateRow_ne h] using hA r c

private theorem is_complex_function_ring.analytic_family_matvec {Q : (E → ℂ) → Prop} (hQ : is_complex_function_ring Q) {m k : Type}
    [Fintype k] (A : E → Matrix m k ℂ) (v : E → k → ℂ) (hA : ∀ i j, Q fun w => A w i j)
    (boolean_component_weight : ∀ j, Q fun w => v w j) (l : m) : Q fun w => (A w *ᵥ v w) l := by
  simp only [Matrix.mulVec, dotProduct]
  exact hQ.height_sum_le_bounded_arithmetic_instances_3 Finset.univ (fun j w => A w l j * v w j) fun j => hQ.2.2 _ _ (hA l j) (boolean_component_weight j)

private theorem linear_map_matrix_expand {n ι : Type} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ →ₗ[ℂ] (ι → ℂ)) (X : Matrix n n ℂ) (l : ι) :
    P X l = ∑ p, ∑ q, X p q * P (Matrix.single p q 1) l := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hs : Matrix.single p q (X p q) = X p q • Matrix.single p q (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, Pi.smul_apply, smul_eq_mul]

private theorem is_complex_function_ring.analytic_family_linear_map {Q : (E → ℂ) → Prop} (hQ : is_complex_function_ring Q) {n ι : Type}
    [Fintype n] [DecidableEq n] (P : Matrix n n ℂ →ₗ[ℂ] (ι → ℂ)) (A : E → Matrix n n ℂ)
    (hA : ∀ i j, Q fun w => A w i j) (l : ι) : Q fun w => P (A w) l := by
  have h_sum_elim_eq : (fun w => P (A w) l) = fun w => ∑ p, ∑ q, A w p q * P (Matrix.single p q 1) l :=
    funext fun w => linear_map_matrix_expand P (A w) l
  rw [h_sum_elim_eq]
  exact hQ.height_sum_le_bounded_arithmetic_instances_3 Finset.univ (fun p w => ∑ q, A w p q * P (Matrix.single p q 1) l) fun p =>
    hQ.height_sum_le_bounded_arithmetic_instances_3 Finset.univ (fun q w => A w p q * P (Matrix.single p q 1) l) fun q =>
      hQ.2.2 _ _ (hA p q) (hQ.1 _)

end Closure

private theorem analytic_at_is_analytic_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) : is_complex_function_ring fun f : E → ℂ => AnalyticAt ℂ f x :=
  ⟨fun _ => analyticAt_const, fun _ _ hf hg => hf.add hg, fun _ _ hf hg => hf.mul hg⟩

private theorem analytic_on_is_analytic_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Set E) : is_complex_function_ring fun f : E → ℂ => AnalyticOnNhd ℂ f D :=
  ⟨fun _ => analyticOnNhd_const, fun _ _ hf hg => hf.add hg, fun _ _ hf hg => hf.mul hg⟩

private theorem is_analytic_family (n0 : triangular_action_conditions) {d : Type} (D : Set (d → ℂ)) :
    is_complex_function_ring fun f : (d → ℂ) → ℂ => algebraic_dependence_identity D f := by
  refine ⟨fun c => ?_, fun f g hf hg => ((n0 _ _ D id).2.2.1 f g hf hg).1,
    fun f g hf hg => ((n0 _ _ D id).2.2.1 f g hf hg).2⟩
  show algebraic_dependence_symmetric_matrix_foundation D id fun _ => c
  simpa using (n0 _ _ D id).2.1 (MvPolynomial.C c)

private theorem exists_max_linear_independent_subset {d V : Type} [Fintype d] [AddCommGroup V]
    [Module ℂ V] (v : ℂ → d → V) (Δ : Set ℂ) (hΔ : Δ.Nonempty) :
    ∃ double_submodule_via_product ∈ Δ, ∃ K : Finset d, LinearIndependent ℂ (fun k : K => v double_submodule_via_product k) ∧
      ∀ u ∈ Δ, ∀ K' : Finset d, LinearIndependent ℂ (fun k : K' => v u k) → K'.card ≤ K.card := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ u ∈ Δ, ∃ K : Finset d, K.card = m ∧ LinearIndependent ℂ (fun k : K => v u k)
  obtain ⟨u0, hu0⟩ := hΔ
  have h0 : P 0 := ⟨u0, hu0, ∅, rfl, linearIndependent_empty_type⟩
  obtain ⟨double_submodule_via_product, hu2, K, hK, hind⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card d)) h0
  exact ⟨double_submodule_via_product, hu2, K, hind, fun u hu K' hK' =>
    hK ▸ Nat.le_findGreatest (Finset.card_le_univ K') ⟨u, hu, K', rfl, hK'⟩⟩

private theorem maximal_indep_spans_all {d V : Type} [AddCommGroup V] [Module ℂ V] [DecidableEq d]
    (v : d → V) (K : Finset d) (hK : LinearIndependent ℂ fun k : K => v k)
    (hmax : ∀ K' : Finset d, LinearIndependent ℂ (fun k : K' => v k) → K'.card ≤ K.card)
    (i : d) : v i ∈ Submodule.span ℂ (Set.range fun k : K => v k) := by
  by_contra h
  have hi : i ∉ K := fun hi => h (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have h_algebraic_indep_2 : LinearIndepOn ℂ v (insert i (K : Set d)) :=
    LinearIndepOn.insert hK (by rwa [Set.image_eq_range])
  rw [← Finset.coe_insert] at h_algebraic_indep_2
  have hle := hmax (insert i K) h_algebraic_indep_2
  rw [Finset.card_insert_of_notMem hi] at hle
  omega

theorem main_theorem_hypotheses_b_result : main_theorem_hypotheses_b_symmetric_matrix_foundation := by
  intro _ n0 n1 d n _ _ ω a Δ D h_intro_b h_extra_54 h_delta_bound_11
  classical
  obtain ⟨double_submodule_via_product, hu2, K, h_extra_hypothesis_3, h_unpair_result⟩ :=
    exists_max_linear_independent_subset (fun u j => ω j (a u)) Δ h_intro_b.ne
  have snd_unpair_in_d : a double_submodule_via_product ∈ D := h_intro_b.maps hu2
  let L := Fintype.linearCombination ℂ (fun k : K => ω k (a double_submodule_via_product))
  have existence_of_differentiable_determinant_function : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext k
    exact Fintype.linearIndependent_iff.1 h_extra_hypothesis_3 c (by simpa [L, Fintype.linearCombination_apply] using hc) k
  obtain ⟨P, hP⟩ := L.exists_leftInverse_of_injective existence_of_differentiable_determinant_function
  have primrec_snd_property : ∀ k : K, P (ω k (a double_submodule_via_product)) = Pi.single k 1 := by
    intro k
    have h1 : L (Pi.single k 1) = ω k (a double_submodule_via_product) := by
      simp [L, Fintype.linearCombination_apply_single]
    rw [← h1, ← LinearMap.comp_apply, hP, LinearMap.id_apply]
  obtain ⟨M, hM⟩ : ∃ M : (d → ℂ) → Matrix K K ℂ, ∀ w, M w = Matrix.of fun (l k : K) => P (ω k w) l :=
    ⟨_, fun _ => rfl⟩
  have hM1 : M (a double_submodule_via_product) = 1 := by
    ext l k
    rw [hM, Matrix.of_apply, primrec_snd_property, Pi.single_apply, Matrix.one_apply]
  have h_product_factorization : ∀ w (c : K → ℂ), P (∑ k, c k • ω k w) = M w *ᵥ c := by
    intro w c
    funext l
    simp [hM, Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply, mul_comm]
  have hindep : ∀ w, (M w).det ≠ 0 → LinearIndependent ℂ (fun k : K => ω k w) := by
    intro w differentiability_of_matrix_determinant
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have combined_geometry_hyp : M w *ᵥ c = 0 := by rw [← h_product_factorization, hc, map_zero]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero differentiability_of_matrix_determinant combined_geometry_hyp)
  obtain ⟨δ, hδ⟩ : ∃ δ : d → n → n → (d → ℂ) → ℂ, ∀ i p q w, δ i p q w =
      (M w).det * ω i w p q - ∑ k, ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have closed : ∀ Q : ((d → ℂ) → ℂ) → Prop, is_complex_function_ring Q → (∀ j p q, Q fun w => ω j w p q) →
      Q (fun w => (M w).det) ∧ (∀ i k, Q fun w => ((M w).adjugate *ᵥ P (ω i w)) k) ∧
        ∀ i p q, Q (δ i p q) := by
    intro Q hQ h_p_divides
    have forall_m_prop : ∀ l k, Q fun w => M w l k := by
      intro l k
      simp only [hM, Matrix.of_apply]
      exact hQ.analytic_family_linear_map P (ω k) (h_p_divides k) l
    have hadj : ∀ i k, Q fun w => ((M w).adjugate *ᵥ P (ω i w)) k := fun i k =>
      hQ.analytic_family_matvec _ _ (hQ.analytic_family_adjugate_entry M forall_m_prop) (fun l => hQ.analytic_family_linear_map P (ω i) (h_p_divides i) l) k
    refine ⟨hQ.det M forall_m_prop, hadj, fun i p q => ?_⟩
    have h_sum_elim_eq : δ i p q = fun w =>
        (M w).det * ω i w p q - ∑ k, ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q :=
      funext (hδ i p q)
    rw [h_sum_elim_eq]
    exact hQ.sub_2 (hQ.2.2 _ _ (hQ.det M forall_m_prop) (h_p_divides i p q))
      (hQ.height_sum_le_bounded_arithmetic_instances_3 Finset.univ (fun k w => ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q) fun k =>
        hQ.2.2 _ _ (hadj i k) (h_p_divides k p q))
  have h_extra_24 := closed _ (analytic_at_is_analytic_family (a double_submodule_via_product)) fun j p q => h_extra_54 j p q (a double_submodule_via_product) snd_unpair_in_d
  have h_main_implication_6 := closed _ (analytic_on_is_analytic_family D) fun j p q => h_extra_54 j p q
  have h_hypothesis_2 := closed _ (is_analytic_family n0 D) fun j p q => h_delta_bound_11 j p q
  have h_scalar_det_zero : (M (a double_submodule_via_product)).det ≠ 0 := by rw [hM1, Matrix.det_one]; exact one_ne_zero
  have det_ne_eventually : ∀ᶠ w in 𝓝 (a double_submodule_via_product), (M w).det ≠ 0 := h_extra_24.1.continuousAt.eventually_ne h_scalar_det_zero
  have h_eventually_zero_2 : ∀ i p q, ∀ᶠ u in 𝓝 double_submodule_via_product, a u ∈ D ∧ δ i p q (a u) = 0 := by
    intro i p q
    have hΔ : ∀ᶠ u in 𝓝 double_submodule_via_product, u ∈ Δ := h_intro_b.isOpen.mem_nhds hu2
    have h_det_ne_zero_eventually : ∀ᶠ u in 𝓝 double_submodule_via_product, (M (a u)).det ≠ 0 :=
      (h_intro_b.analytic double_submodule_via_product hu2).continuousAt.tendsto.eventually det_ne_eventually
    filter_upwards [hΔ, h_det_ne_zero_eventually] with u hu differentiability_of_matrix_determinant
    refine ⟨h_intro_b.maps hu, ?_⟩
    have h_deformation := maximal_indep_spans_all (fun j => ω j (a u)) K (hindep _ differentiability_of_matrix_determinant)
      (fun K' hK' => h_unpair_result u hu K' hK') i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_deformation
    have hPi : P (ω i (a u)) = M (a u) *ᵥ c := by rw [← hc, h_product_factorization]
    have hadj : (M (a u)).adjugate *ᵥ P (ω i (a u)) = (M (a u)).det • c := by
      rw [hPi, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hentry : ω i (a u) p q = ∑ k, c k * ω k (a u) p q := by
      rw [← hc, Matrix.sum_apply]
      simp [Matrix.smul_apply]
    rw [hδ, hadj, hentry, Finset.mul_sum]
    simp [mul_assoc]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i p q, ∀ w ∈ D, δ i p q w = 0 := fun i p q =>
    (n1 d).1 D (δ i p q) a double_submodule_via_product h_intro_b.h_domain_open h_intro_b.conv.isPreconnected (h_main_implication_6.2.2 i p q)
      (h_hypothesis_2.2.2 i p q) (h_intro_b.ind double_submodule_via_product hu2) (h_eventually_zero_2 i p q)
  refine ⟨double_submodule_via_product, hu2, K, fun i k w => ((M w).det)⁻¹ * ((M w).adjugate *ᵥ P (ω i w)) k,
    fun i k => (h_extra_24.1.inv h_scalar_det_zero).mul (h_extra_24.2.1 i k), ?_⟩
  filter_upwards [det_ne_eventually, h_intro_b.h_domain_open.mem_nhds snd_unpair_in_d] with w differentiability_of_matrix_determinant h_witness_67
  refine ⟨hindep w differentiability_of_matrix_determinant, fun i => ?_⟩
  ext p q
  have h := house_zero_eq_zero_house_function_and_theta_polynomials i p q w h_witness_67
  rw [hδ] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, eq_comm, inv_mul_eq_iff_eq_mul₀ differentiability_of_matrix_determinant]
  linear_combination -h

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
