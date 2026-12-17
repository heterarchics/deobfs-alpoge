module
public import Proofs.integral_lift_descent_bounds
public import Proofs.iterated_derivations_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.approximation_height_valuation
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

section section_name_8
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def approximation_relation_def (F : Type) [Field F] [Algebra F K] (t y : K) (n d : ℕ) (f : K) : Prop :=
  ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ bounded_bivariate_polynomial A n ∧ B.natDegree ≤ d ∧
    aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

private theorem approximation_relation_def.mono {t y f : K} {n d n' d' : ℕ} (h : approximation_relation_def F t y n d f) (hn : n ≤ n') (hd
    : d ≤ d') :
    approximation_relation_def F t y n' d' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hn, fun i => (hA.2 i).trans hn⟩, h_l1_norm_height.trans hd, he⟩

private theorem height_bound_implies_symmetric_approximation [NumberField F] {t y f : K} {g : ℕ} {H : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) :
    approximation_relation_def F t y g g f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, -, -, he⟩ := h
  exact ⟨A, B, hB, hA, h_l1_norm_height, he⟩

private theorem ht_nonneg_heights_valuations_kahler_3 [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_zero_heights_valuations_kahler_2 [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private theorem Lp_has_measurable_rep [NumberField F] {t y f : K} {g : ℕ} (h : approximation_relation_def F t y g g f) : ∃ H : ℝ,
    homogeneous_eval_membership_relation F t y g H f := by
  classical
  obtain ⟨A, B, hB, hA, h_l1_norm_height, he⟩ := h
  set H : ℝ := (∑ i ∈ A.support, ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j)) +
    ∑ j ∈ B.support, ht (B.coeff j)
  have h1 : 0 ≤ ∑ i ∈ A.support, ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg_heights_valuations_kahler_3 _
  have h2 : 0 ≤ ∑ j ∈ B.support, ht (B.coeff j) := Finset.sum_nonneg fun j _ => ht_nonneg_heights_valuations_kahler_3 _
  refine ⟨H, A, B, hB, hA, h_l1_norm_height, fun i j => ?_, fun j => ?_, he⟩
  · by_cases hij : (A.coeff i).coeff j = 0
    · rw [hij, ht_zero_heights_valuations_kahler_2]; linarith
    · have hi : i ∈ A.support := by
        rw [Polynomial.mem_support_iff]; intro h0; rw [h0] at hij; exact hij (coeff_zero j)
      have hj : j ∈ (A.coeff i).support := Polynomial.mem_support_iff.mpr hij
      have := (Finset.single_le_sum (fun j _ => ht_nonneg_heights_valuations_kahler_3 ((A.coeff i).coeff j)) hj).trans
        (Finset.single_le_sum (f := fun i => ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j))
          (fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg_heights_valuations_kahler_3 _) hi)
      linarith
  · by_cases hj : B.coeff j = 0
    · rw [hj, ht_zero_heights_valuations_kahler_2]; linarith
    · have := Finset.single_le_sum (fun j _ => ht_nonneg_heights_valuations_kahler_3 (B.coeff j))
          (Polynomial.mem_support_iff.mpr hj)
      linarith

private theorem approximation_zero_element (t y : K) (n d : ℕ) : approximation_relation_def F t y n d 0 :=
  ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp, by simp⟩

private theorem approximation_relation_def.add {t y a b : K} {n n₁ n₂ d₁ d₂ : ℕ} (ha : approximation_relation_def F t y n₁ d₁ a)
    (hb : approximation_relation_def F t y n₂ d₂ b) (h₁ : n₁ + d₂ ≤ n) (h₂ : n₂ + d₁ ≤ n) :
    approximation_relation_def F t y n (d₁ + d₂) (a + b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, hd₁, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, hd₂, he₂⟩ := hb
  refine ⟨C B₂ * A₁ + C B₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (hA₁.1.trans (by omega))
    · exact (natDegree_C_mul_le _ _).trans (hA₂.1.trans (by omega))
  · rw [coeff_add, coeff_C_mul, coeff_C_mul]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have := hA₁.2 i; omega)
    · exact natDegree_mul_le.trans (by have := hA₂.2 i; omega)
  · exact natDegree_mul_le.trans (by omega)
  · simp only [eval₂_add, eval₂_mul, eval₂_C, map_mul, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom] at he₁ he₂ ⊢
    linear_combination (aeval t B₂) * he₁ + (aeval t B₁) * he₂

private theorem approximation_relation_def.approximation_mul_scalar_power {t y f : K} {n d : ℕ} (h : approximation_relation_def F t y n d f) (c : F) (j : ℕ)
    :
    approximation_relation_def F t y (n + j) d (algebraMap F K c * t ^ j * f) := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, he⟩ := h
  refine ⟨C (C c * X ^ j) * A, B, hB, ⟨?_, fun i => ?_⟩, h_l1_norm_height, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [coeff_C_mul]
    exact natDegree_mul_le.trans (by have := hA.2 i; have := natDegree_C_mul_X_pow_le c j; omega)
  · simp only [eval₂_mul, eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at he ⊢
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    linear_combination (algebraMap F K c * t ^ j) * he

private theorem approximation_finset_sum {ι : Type} (s : Finset ι) (t y : K) (f : ι → K) {n₀ d₀ : ℕ}
    (h : ∀ i ∈ s, approximation_relation_def F t y n₀ d₀ (f i)) :
    approximation_relation_def F t y (n₀ + s.card * d₀) (s.card * d₀) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using approximation_zero_element (F := F) t y n₀ 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := approximation_relation_def.add h1 h2 (n := n₀ + (s.card + 1) * d₀) (by nlinarith) (by nlinarith)
    convert this using 1
    ring

private theorem encard_union_le_sum_encard_approximation_height_valuation {ι α : Type} (s : Finset ι) (A : ι → Set α) :
    (⋃ i ∈ s, A i).encard ≤ ∑ i ∈ s, (A i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

private theorem valuation_add_le_approximation_height_valuation [NumberField F] (h_approximation : ultrafilter_limit_field_axioms) (O : upper_range_set F K) {a b : K} (ha :
    a ∈ O.1) (hb : b ∈ O.1) :
    valuation_apply_x O (a + b) = valuation_apply_x O a + valuation_apply_x O b := by
  obtain ⟨φ, hφ, -, -⟩ := (h_approximation F K).1 O
  rw [← hφ ⟨a + b, add_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_add]
  rfl

private theorem valuation_mul_height_bounds_and_valuations_2 [NumberField F] (h_approximation : ultrafilter_limit_field_axioms) (O : upper_range_set F K) {a b : K} (ha :
    a ∈ O.1) (hb : b ∈ O.1) :
    valuation_apply_x O (a * b) = valuation_apply_x O a * valuation_apply_x O b := by
  obtain ⟨φ, hφ, -, -⟩ := (h_approximation F K).1 O
  rw [← hφ ⟨a * b, mul_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_mul]
  rfl

private theorem valuation_finite_linear_combination [NumberField F] (h_approximation : ultrafilter_limit_field_axioms) (O : upper_range_set F K) {ι : Type} (s :
    Finset ι) (c : ι → F)
    (f : ι → K) (hf : ∀ i ∈ s, f i ∈ O.1) :
    valuation_apply_x O (∑ i ∈ s, algebraMap F K (c i) * f i) = ∑ i ∈ s, c i * valuation_apply_x O (f i) := by
  classical
  have hc : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  induction s using Finset.induction_on with
  | empty =>
    simpa using (h_approximation F K).1 O |>.elim fun φ h => h.2.1 0
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ O.1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, valuation_add_le_approximation_height_valuation h_approximation O
      (mul_mem (hc _) (hf a (Finset.mem_insert_self a s)))
      (Subring.sum_mem _ fun i hi => mul_mem (hc _) (hs i hi)), ih hs,
      valuation_mul_height_bounds_and_valuations_2 h_approximation O (hc _) (hf a (Finset.mem_insert_self a s))]
    obtain ⟨φ, -, boolean_component_weight, -⟩ := (h_approximation F K).1 O
    rw [boolean_component_weight]

private theorem vanishing_locus_cardinality_bound [NumberField F] (formally_smooth : basis_properties_conjecture) {G : ℕ → ℕ} (h_mem_4 : main_theorem_statement_heights_valuations_kahler G)
    {𝓑 : witt_polynomial_data F K} {P₁ : F[X][X]} {y : K} {g₂ : ℕ} {H₁ : ℝ} (hS : basis_structure 𝓑 P₁ y g₂ H₁)
    (c : 𝓑.witt_polynomial_data_index_type → F) (hc : c ≠ 0) :
    {O : upper_range_set F K | valuation_apply_x O (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0}.encard ≤ G ((g₂ + 2) ^ 2) :=
        by
  classical
  set f := ∑ b, algebraMap F K (c b) * 𝓑.s b
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    intro h0
    apply hc
    have hli := (formally_smooth F K 𝓑).1
    rw [Fintype.linearIndependent_iff] at hli
    funext b
    refine hli c ?_ b
    simpa [f, Algebra.smul_def] using h0
  have log_height_bound_2 : ∀ b ∈ (Finset.univ : Finset 𝓑.witt_polynomial_data_index_type),
      approximation_relation_def F 𝓑.t y (2 * g₂) g₂ (algebraMap F K (c b) * 𝓑.s b) := by
    intro b _
    have h := (height_bound_implies_symmetric_approximation (hS.basis b.1).2).approximation_mul_scalar_power (c b) (b.2 : ℕ)
    have hj : (b.2 : ℕ) ≤ g₂ := by have := b.2.2; have := hS.degree_index_bound b.1; omega
    have h' := h.mono (n' := 2 * g₂) (d' := g₂) (by omega) le_rfl
    simpa [witt_polynomial_data.s, mul_assoc] using h'
  have hsum := approximation_finset_sum Finset.univ 𝓑.t y _ log_height_bound_2
  have hcard : (Finset.univ : Finset 𝓑.witt_polynomial_data_index_type).card ≤ g₂ := hS.card_le
  have hR := hsum.mono (n' := (g₂ + 2) ^ 2) (d' := (g₂ + 2) ^ 2) (by nlinarith) (by nlinarith)
  obtain ⟨partial_sum_of_derivative_norms, h_def_2⟩ := Lp_has_measurable_rep hR
  set H' := max H₁ partial_sum_of_derivative_norms
  have h_mem_span : homogeneous_eval_membership_relation F 𝓑.t y ((g₂ + 2) ^ 2) H' f := by
    obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := h_def_2
    exact ⟨A, B, hB, hA, h_l1_norm_height, fun i j => (h_remaining_5 i j).trans (le_max_right _ _),
      fun j => (h_m_bound j).trans (le_max_right _ _), he⟩
  have total_coeff_degree : bounded_bivariate_polynomial P₁ ((g₂ + 2) ^ 2) :=
    ⟨hS.degree.1.trans (by nlinarith), fun i => (hS.degree.2 i).trans (by nlinarith)⟩
  have hL := ((h_mem_4 F K P₁ 𝓑.t y 𝓑.D ((g₂ + 2) ^ 2) H' hS.model 𝓑.det_t_eq_one total_coeff_degree
    (hS.height_le.trans (le_max_left _ _))).2 f f h_mem_span h_mem_span).2.1 rational_in_zmultiples_implies_zero
  exact (Set.encard_le_encard fun O hO => Or.inl hO).trans hL

end section_name_8

section Points
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]


private theorem height_one_heights_valuations_kahler : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

private theorem nonneg_approximation_height_valuation (P : F[X][X]) : 0 ≤ max_coeff_nat_abs P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_heights_valuations_kahler_3 _

private theorem admissible_family_coefficient_ring_hom_zero (h_approximation : ultrafilter_limit_field_axioms) (O : upper_range_set F K) : valuation_apply_x O 0 = 0 := by
  obtain ⟨φ, hφ, -, -⟩ := (h_approximation F K).1 O
  have := hφ 0
  simpa using this.symm

omit [NumberField F] in
private theorem nonzero_valuation_implies_in_ring {O : upper_range_set F K} {f : K} (h : valuation_apply_x O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [valuation_apply_x, hf])

private theorem encard_union_bound {ι α : Type} (s : Finset ι) (A : ι → Set α) (c : ℕ∞)
    (h : ∀ i ∈ s, (A i).encard ≤ c) : (⋃ i ∈ s, A i).encard ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    refine (Set.encard_union_le _ _).trans ?_
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    push_cast
    ring

private theorem encard_union_le_add {α : Type} {s t : Set α} {a b : ℕ∞} (hs : s.encard ≤ a)
    (ht : t.encard ≤ b) : (s ∪ t).encard ≤ a + b :=
  (Set.encard_union_le s t).trans (add_le_add hs ht)

omit [NumberField F] [Field K] [Algebra F K] in
private theorem det_natDegree_le_card_mul {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n F[X]) {b :
    ℕ}
    (h : ∀ i j, (A i j).natDegree ≤ b) : A.det.natDegree ≤ Fintype.card n * b := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ i, (A (σ i) i).natDegree ≤ ∑ _i : n, b := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card n * b := by simp

omit [NumberField F] in
private theorem trace_product_omega (𝓑 : witt_polynomial_data F K) (l l' : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l') =
      ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) * aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' 0) := by
  have hgen : ∀ p : F[X], algebraMap F⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen F 𝓑.t) p) = aeval 𝓑.t p :=
    fun p => by rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [𝓑.mul_eq, map_sum, Finset.sum_eq_single 0]
  · rw [𝓑.omega_zero_eq_one, mul_one, ← hgen, Algebra.trace_algebraMap, finrank_eq_card_basis 𝓑.ω,
        Fintype.card_fin,
      nsmul_eq_mul]
  · intro a _ ha
    rw [← hgen, ← Algebra.smul_def, LinearMap.map_smul, 𝓑.trace_eq_aeval_minpoly a ha, smul_zero]
  · simp

private theorem table_zero_det_nonzero (𝓑 : witt_polynomial_data F K) :
    (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 := by
  intro h
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable F⟮𝓑.t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  apply Algebra.discr_not_zero_of_basis F⟮𝓑.t⟯ 𝓑.ω
  set ψ := (aeval (AdjoinSimple.gen F 𝓑.t) : F[X] →ₐ[F] F⟮𝓑.t⟯).toRingHom
  have hM : Algebra.traceMatrix F⟮𝓑.t⟯ 𝓑.ω =
      ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) • (Matrix.of fun l l' => 𝓑.table l l' 0).map ψ := by
    ext l l'
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, trace_product_omega]
    simp [ψ, Matrix.smul_apply]
  rw [Algebra.discr_def, hM, Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h,
      map_zero,
    mul_zero]

def chain_and_tails_property (𝓑 : witt_polynomial_data F K) (y t₀ y₀ : K) (A H₁ : ℝ) (O : upper_range_set F K) : Prop :=
  (∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
  (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (valuation_apply_x O 𝓑.t) ≠ 0 ∧
  (∀ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, valuation_apply_x O 𝓑.t ≠ (e : ℕ)) ∧
  (∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1) ∧
  ht (valuation_apply_x O y) ≤ A * (1 + H₁ + ht (valuation_apply_x O 𝓑.t)) ∧
  (∀ l, ht (valuation_apply_x O (𝓑.ω l)) ≤ A * (1 + H₁ + ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y)) ∧
    ht (valuation_apply_x O (𝓑.dual l)) ≤ A * (1 + H₁ + ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y))) ∧
  ht (valuation_apply_x O 𝓑.t) ≤ A * (1 + H₁ + ht (valuation_apply_x O t₀)) ∧
  ht (valuation_apply_x O t₀) ≤ A * (1 + H₁ + ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y)) ∧
  ht (valuation_apply_x O y₀) ≤ A * (1 + H₁ + ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y))

theorem exists_few_bad_valuations (h_approximation : ultrafilter_limit_field_axioms) {G : ℕ → ℕ} (h_mem_4 : main_theorem_statement_heights_valuations_kahler G)
    (hC : transcendental_extension_with_trivial_residues_heights_valuations_kahler F K) {𝓑 : witt_polynomial_data F K} {P₁ : F[X][X]} {y t₀ y₀ : K} {g₂ : ℕ} {H₁ : ℝ}
    (hS : basis_structure 𝓑 P₁ y g₂ H₁) (ht₀ : homogeneous_eval_membership_relation F 𝓑.t y g₂ H₁ t₀) (hy₀ : homogeneous_eval_membership_relation F 𝓑.t y g₂ H₁ y₀)
    (pred_trace : Transcendental F t₀) (hG : 1 ≤ G g₂) :
    ∃ submodule_bound_def : Set (upper_range_set F K), submodule_bound_def.encard ≤ ((8 * g₂ ^ 3 + 8) * G g₂ : ℕ) ∧
      ∀ O ∉ submodule_bound_def, chain_and_tails_property 𝓑 y t₀ y₀ (G g₂) H₁ O := by
  classical
  have hfd : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hm : 𝓑.m + 1 ≤ g₂ := by
    rw [← hrank, ← hS.model.natDegree_eq]; exact hS.degree.1
  have hH₁ : 0 ≤ H₁ := (nonneg_approximation_height_valuation P₁).trans hS.height_le
  have height_zero_one_bound : ∀ x : F, x = 0 ∨ x = 1 → ht x ≤ H₁ := by
    rintro x (rfl | rfl)
    · rw [ht_zero_heights_valuations_kahler_2]; exact hH₁
    · rw [height_one_heights_valuations_kahler]; exact hH₁
  have option_equiv_eq : homogeneous_eval_membership_relation F 𝓑.t y g₂ H₁ 𝓑.t := by
    refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => height_zero_one_bound _ ?_, fun j => height_zero_one_bound
        _ ?_, by simp⟩
    · rw [coeff_C]; split_ifs <;> simp; omega
    · rw [coeff_C]; split_ifs
      · rw [coeff_X]; split_ifs <;> simp
      · simp
    · rw [coeff_one]; split_ifs <;> simp
  have r_eq_aeval_ratio : homogeneous_eval_membership_relation F 𝓑.t y g₂ H₁ y := by
    refine ⟨X, 1, one_ne_zero, ⟨by simp; omega, fun i => ?_⟩, by simp, fun i j => height_zero_one_bound _ ?_, fun j
        => height_zero_one_bound _ ?_, by simp⟩
    · rw [coeff_X]; split_ifs <;> simp
    · rw [coeff_X]; split_ifs
      · rw [coeff_one]; split_ifs <;> simp
      · simp
    · rw [coeff_one]; split_ifs <;> simp
  obtain ⟨h_lift_4, h_closed_bound⟩ := h_mem_4 F K P₁ 𝓑.t y 𝓑.D g₂ H₁ hS.model 𝓑.det_t_eq_one hS.degree hS.height_le
  have product_le_exponential : ∀ a, homogeneous_eval_membership_relation F 𝓑.t y g₂ H₁ a → a ≠ 0 → ∃ S : Set (upper_range_set F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S,
      valuation_apply_x O a ≠ 0 ∧ ht (valuation_apply_x O a) ≤ G g₂ * (1 + H₁ + ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y)) := by
    intro a ha ha0
    refine ⟨_, (h_closed_bound a a ha ha).2.1 ha0, fun O hO => ?_⟩
    simpa only [Set.mem_ofPred_eq, not_or, not_lt] using hO
  have card_le_two_pow_threshold : ∀ a b, homogeneous_eval_membership_relation F 𝓑.t y g₂ H₁ a → homogeneous_eval_membership_relation F 𝓑.t y g₂ H₁ b → 𝓑.D a ≠ 0 → ∃ S : Set (upper_range_set F K),
      S.encard ≤ G g₂ ∧ ∀ O ∉ S, ht (valuation_apply_x O b) ≤ G g₂ * (1 + H₁ + ht (valuation_apply_x O a)) := by
    intro a b ha hb algebra_map_prod
    refine ⟨_, (h_closed_bound a b ha hb).2.2 algebra_map_prod, fun O hO => ?_⟩
    simpa only [Set.mem_ofPred_eq, not_lt] using hO
  have last_component_2 : ∀ c : F, {O : upper_range_set F K | valuation_apply_x O 𝓑.t = c}.encard ≤ ((2 * g₂ : ℕ) : ℕ∞) := fun c =>
    ((h_approximation F K).2 𝓑.t 𝓑.transcendental hfd c).trans (by rw [hrank]; exact_mod_cast (by omega))
  have h_disc_nonzero : 𝓑.D t₀ ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := derivation_kernel_linear_independence.kernel_derivation_in_base hC 𝓑 h
    exact pred_trace (hc ▸ isAlgebraic_algebraMap c)
  have h_t0_ne_zero : t₀ ≠ 0 := by
    rintro rfl; exact pred_trace isAlgebraic_zero
  obtain ⟨card_le_two_bound, h_card_bound_21, h_card_bound_29⟩ := card_le_two_pow_threshold _ _ option_equiv_eq r_eq_aeval_ratio (by rw [𝓑.det_t_eq_one]; exact one_ne_zero)
  obtain ⟨card_le_two_pow, h_card_le_two_pow_2, h_card_le_two_pow⟩ := card_le_two_pow_threshold _ _ ht₀ option_equiv_eq h_disc_nonzero
  obtain ⟨prod_le_exp, h_bound_52, h_product_le_exp⟩ := product_le_exponential _ ht₀ h_t0_ne_zero
  obtain ⟨h_set_encard, h_encard_bound, h_encard_bound_7⟩ : ∃ S : Set (upper_range_set F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S,
      ht (valuation_apply_x O y₀) ≤ G g₂ * (1 + H₁ + ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y)) := by
    by_cases hy0 : y₀ = 0
    · refine ⟨∅, by simp, fun O _ => ?_⟩
      rw [hy0, admissible_family_coefficient_ring_hom_zero h_approximation, ht_zero_heights_valuations_kahler_2]
      exact mul_nonneg (Nat.cast_nonneg _)
        (by linarith [ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O 𝓑.t), ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O y)])
    · obtain ⟨S, h1, h2⟩ := product_le_exponential y₀ hy₀ hy0
      exact ⟨S, h1, fun O hO => (h2 O hO).2⟩
  have hω : ∀ l, ∃ S : Set (upper_range_set F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S, valuation_apply_x O (𝓑.ω l) ≠ 0 ∧
      ht (valuation_apply_x O (𝓑.ω l)) ≤ G g₂ * (1 + H₁ + ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y)) :=
    fun l => product_le_exponential _ (hS.basis l).1 (𝓑.ω.ne_zero l)
  have hd : ∀ l, ∃ S : Set (upper_range_set F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S, valuation_apply_x O (𝓑.dual l) ≠ 0 ∧
      ht (valuation_apply_x O (𝓑.dual l)) ≤ G g₂ * (1 + H₁ + ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y)) := by
    intro l
    refine product_le_exponential _ (hS.basis l).2 fun h => ?_
    have := 𝓑.dual_basis_trace_identity l l
    simp [h] at this
  choose h_omega_choice h_third_3 omega_witness using hω
  choose ideal_power_estimates hSd h_construction using hd
  set p := (Matrix.of fun l l' => 𝓑.table l l' 0).det with min_fac_def
  have hp : p ≠ 0 := table_zero_det_nonzero 𝓑
  have hpdeg : p.natDegree ≤ (𝓑.m + 1) * (2 * g₂) := by
    refine (det_natDegree_le_card_mul _ fun l l' => ?_).trans (by rw [Fintype.card_fin])
    simp only [Matrix.of_apply]
    by_cases h : 𝓑.table l l' 0 = 0
    · simp [h]
    · have := 𝓑.hermite_degree_bound l l' 0 h
      have := hS.degree_index_bound l
      have := hS.degree_index_bound l'
      omega
  set tensor_table_root_union := ⋃ c ∈ p.roots.toFinset, {O : upper_range_set F K | valuation_apply_x O 𝓑.t = c}
  set h_tuple_decompose := ⋃ e ∈ Finset.range (Fintype.card 𝓑.witt_polynomial_data_index_type + 1), {O : upper_range_set F K | valuation_apply_x O 𝓑.t = ((e :
      ℕ) : F)}
  set S0 := {O : upper_range_set F K | ¬ (𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
  refine ⟨S0 ∪ card_le_two_bound ∪ (⋃ l ∈ Finset.univ, h_omega_choice l) ∪ (⋃ l ∈ Finset.univ, ideal_power_estimates l) ∪ card_le_two_pow ∪ prod_le_exp ∪ h_set_encard ∪ tensor_table_root_union
      ∪ h_tuple_decompose,
    ?_, fun O hO => ?_⟩
  · have h_bound_property : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g₂ := hS.card_le
    have hroots : p.roots.toFinset.card ≤ (𝓑.m + 1) * (2 * g₂) :=
      (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hpdeg)
    have e1 := encard_union_bound Finset.univ h_omega_choice _ fun l _ => h_third_3 l
    have e2 := encard_union_bound Finset.univ ideal_power_estimates _ fun l _ => hSd l
    have eval_rename_sum_inr_eq_aeval_map := encard_union_bound p.roots.toFinset (fun c => {O : upper_range_set F K | valuation_apply_x O 𝓑.t = c})
        _
      fun c _ => last_component_2 c
    have bounded_rational_projection_from_linear_map := encard_union_bound (Finset.range (Fintype.card 𝓑.witt_polynomial_data_index_type + 1))
      (fun e => {O : upper_range_set F K | valuation_apply_x O 𝓑.t = ((e : ℕ) : F)}) _ fun e _ => last_component_2 _
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_range] at e1 e2 bounded_rational_projection_from_linear_map
    have cubic_diophantine_bound_for_helper_fn := encard_union_le_add (encard_union_le_add (encard_union_le_add (encard_union_le_add
      (encard_union_le_add (encard_union_le_add (encard_union_le_add (encard_union_le_add h_lift_4
          h_card_bound_21) e1) e2)
        h_card_le_two_pow_2) h_bound_52) h_encard_bound) eval_rename_sum_inr_eq_aeval_map) bounded_rational_projection_from_linear_map
    refine cubic_diophantine_bound_for_helper_fn.trans ?_
    have logHeight_nat_bound : G g₂ + G g₂ + (𝓑.m + 1) * G g₂ + (𝓑.m + 1) * G g₂ + G g₂ + G g₂ + G g₂ +
        p.roots.toFinset.card * (2 * g₂) + (Fintype.card 𝓑.witt_polynomial_data_index_type + 1) * (2 * g₂) ≤ (8 * g₂ ^ 3 + 8)
            * G g₂ := by
      have h1 : p.roots.toFinset.card * (2 * g₂) ≤ (𝓑.m + 1) * (2 * g₂) * (2 * g₂) :=
        Nat.mul_le_mul_right _ hroots
      have h2 : (𝓑.m + 1) * (2 * g₂) * (2 * g₂) ≤ 4 * g₂ ^ 3 := by
        have := Nat.mul_le_mul_right (4 * g₂ * g₂) hm
        nlinarith
      have h3 : (Fintype.card 𝓑.witt_polynomial_data_index_type + 1) * (2 * g₂) ≤ (g₂ + 1) * (2 * g₂) := Nat.mul_le_mul_right
          _ (by omega)
      have h4 : (𝓑.m + 1) * G g₂ ≤ g₂ * G g₂ := Nat.mul_le_mul_right _ hm
      have hg1 : 1 ≤ g₂ := by omega
      have h5 : g₂ ≤ g₂ ^ 3 := by nlinarith
      have cayley_cont_result : 4 * g₂ ^ 3 + (g₂ + 1) * (2 * g₂) ≤ 6 * g₂ ^ 3 + 3 := by
        rcases Nat.lt_or_ge g₂ 2 with h | h
        · interval_cases g₂; norm_num
        · have h' : g₂ + 1 ≤ g₂ * g₂ := by nlinarith
          have h'' : (g₂ + 1) * g₂ ≤ g₂ * g₂ * g₂ := Nat.mul_le_mul_right _ h'
          nlinarith
      have reduction_coordinate_height_dichotomy : 4 * g₂ ^ 3 + (g₂ + 1) * (2 * g₂) ≤ (6 * g₂ ^ 3 + 3) * G g₂ :=
        cayley_cont_result.trans (Nat.le_mul_of_pos_right _ hG)
      have h7 : g₂ * G g₂ ≤ g₂ ^ 3 * G g₂ := Nat.mul_le_mul_right _ h5
      nlinarith
    calc _ = (((G g₂ + G g₂ + (𝓑.m + 1) * G g₂ + (𝓑.m + 1) * G g₂ + G g₂ + G g₂ + G g₂ +
        p.roots.toFinset.card * (2 * g₂) + (Fintype.card 𝓑.witt_polynomial_data_index_type + 1) * (2 * g₂) : ℕ)) : ℕ∞) := by
            push_cast; ring
      _ ≤ _ := by exact_mod_cast logHeight_nat_bound
  · simp only [Set.mem_union, not_or] at hO
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hy⟩, h_omega_ge_half⟩, hd'⟩, hτ⟩, height_of_finite_family_nonneg⟩, hy0⟩, det_bound_divisibility⟩, hint⟩ := hO
    have h_not_mem_2 : ∀ l, O ∉ h_omega_choice l := fun l h => h_omega_ge_half (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, h⟩)
    have h_d_prime_le_six_d : ∀ l, O ∉ ideal_power_estimates l := fun l h => hd' (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, h⟩)
    have k_nonneg : 𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1 := by
      by_contra h; exact h0 h
    refine ⟨k_nonneg.2.2, fun h => det_bound_divisibility (Set.mem_iUnion₂.mpr ⟨valuation_apply_x O 𝓑.t, ?_, rfl⟩), fun e he h => hint
      (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_range.mpr (by omega), h⟩), ?_, h_card_bound_29 O hy, fun l =>
      ⟨(omega_witness l O (h_not_mem_2 l)).2, (h_construction l O (h_d_prime_le_six_d l)).2⟩, h_card_le_two_pow O hτ, (h_product_le_exp O height_of_finite_family_nonneg).2, h_encard_bound_7 O hy0⟩
    · exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h)
    · rintro f (rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact k_nonneg.1
      · exact k_nonneg.2.1
      · exact nonzero_valuation_implies_in_ring (omega_witness l O (h_not_mem_2 l)).1
      · exact nonzero_valuation_implies_in_ring (h_construction l O (h_d_prime_le_six_d l)).1

theorem pigeonhole_valuation_tuple (h_approximation : ultrafilter_limit_field_axioms) (formally_smooth : basis_properties_conjecture) {G : ℕ → ℕ} (h_mem_4 : main_theorem_statement_heights_valuations_kahler G)
    {𝓑 : witt_polynomial_data F K} {P₁ : F[X][X]} {y : K} {g₂ : ℕ} {H₁ : ℝ} (hS : basis_structure 𝓑 P₁ y g₂ H₁)
    (T : Set (upper_range_set F K))
    (hmem : ∀ O ∈ T, ∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1)
    (term_zckgja : ∀ O ∈ T, ∀ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, valuation_apply_x O 𝓑.t ≠ (e : ℕ))
    (hcard : ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < T.encard) :
    ∃ q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K, (∀ j, q j ∈ T) ∧ separating_valuations_heights_valuations_kahler 𝓑 q := by
  classical
  have last_component_2 : ∀ c : F, {O : upper_range_set F K | valuation_apply_x O 𝓑.t = c}.encard ≤ ((2 * g₂ : ℕ) : ℕ∞) := by
    intro c
    have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    have hr : finrank F⟮𝓑.t⟯ K ≤ g₂ := by rw [← hS.model.natDegree_eq]; exact hS.degree.1
    exact ((h_approximation F K).2 𝓑.t 𝓑.transcendental hfin c).trans (Nat.cast_le.mpr (by omega))
  set h_upper_range : upper_range_set F K → F := fun O => valuation_apply_x O 𝓑.t with h_val_eq_shift
  have hW : ((G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < (h_upper_range '' T).encard := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h_finite_subset : (h_upper_range '' T).Finite := Set.finite_of_encard_le_coe hle
    have hsub : T ⊆ ⋃ c ∈ h_finite_subset.toFinset, {O : upper_range_set F K | valuation_apply_x O 𝓑.t = c} := by
      intro O hO
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
      exact ⟨h_upper_range O, ⟨O, hO, rfl⟩, rfl⟩
    have h1 := (Set.encard_le_encard hsub).trans (encard_union_le_sum_encard_approximation_height_valuation _ _)
    have h2 : ∑ c ∈ h_finite_subset.toFinset, {O : upper_range_set F K | valuation_apply_x O 𝓑.t = c}.encard ≤
        h_finite_subset.toFinset.card • ((2 * g₂ : ℕ) : ℕ∞) := Finset.sum_le_card_nsmul _ _ _ fun c _ => last_component_2
            c
    have h3 : (h_finite_subset.toFinset.card : ℕ∞) ≤ (G ((g₂ + 2) ^ 2) : ℕ) := by
      rw [← h_finite_subset.encard_eq_coe_toFinset_card]; exact hle
    have h4 : h_finite_subset.toFinset.card * (2 * g₂) ≤ 2 * g₂ * G ((g₂ + 2) ^ 2) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by exact_mod_cast h3)
    have h5 : T.encard ≤ ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) := by
      refine (h1.trans h2).trans ?_
      rw [nsmul_eq_mul]
      exact_mod_cast h4
    exact absurd (hcard.trans_le h5) (lt_irrefl _)
  obtain ⟨W', h_encard_eq, encard_eq_subset⟩ := Set.exists_subset_encard_eq
    (k := ((G ((g₂ + 2) ^ 2) + 1 : ℕ) : ℕ∞)) (by push_cast; exact Order.add_one_le_of_lt hW)
  have h_finite_dim_4 : W'.Finite := Set.finite_of_encard_eq_coe encard_eq_subset
  have : Nonempty (upper_range_set F K) := by
    obtain ⟨O, -⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hcard).ne'
    exact ⟨O⟩
  set σ : F → upper_range_set F K := Function.invFunOn h_upper_range T
  have hσ : ∀ c ∈ W', σ c ∈ T ∧ valuation_apply_x (σ c) 𝓑.t = c := by
    intro c hc
    obtain ⟨O, hO, valuation_char⟩ := h_encard_eq hc
    exact ⟨Function.invFunOn_mem ⟨O, hO, valuation_char⟩, Function.invFunOn_eq ⟨O, hO, valuation_char⟩⟩
  have aeval_membership : ∀ O ∈ T, ∀ b, 𝓑.s b ∈ O.1 := by
    intro O hO b
    exact mul_mem (pow_mem (hmem O hO _ (Or.inl rfl)) _)
      (hmem O hO _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩))))
  set r : W' → (𝓑.witt_polynomial_data_index_type → F) := fun c b => valuation_apply_x (σ c.1) (𝓑.s b)
  have h_deformation : Submodule.span F (Set.range r) = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨φ, phi_bound, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 kernel_nonzero)
    set c : 𝓑.witt_polynomial_data_index_type → F := fun b => φ (fun j => if b = j then 1 else 0)
    have hφ : ∀ v, φ v = ∑ b, c b * v b := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [c, smul_eq_mul, mul_comm]
    have hc : c ≠ 0 := by
      intro h0
      apply phi_bound
      ext v
      simp [hφ, h0]
    have hz : σ '' W' ⊆ {O : upper_range_set F K | valuation_apply_x O (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0} := by
      rintro _ ⟨w, hw, rfl⟩
      have h0 : φ (r ⟨w, hw⟩) = 0 := hle (Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩)
      rw [hφ] at h0
      change valuation_apply_x (σ w) (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0
      rw [valuation_finite_linear_combination h_approximation _ _ _ _ fun b _ => aeval_membership _ (hσ w hw).1 b]
      exact h0
    have hinj : Set.InjOn σ W' := by
      intro a ha b hb hab
      rw [← (hσ a ha).2, ← (hσ b hb).2, hab]
    have h1 := (Set.encard_le_encard hz).trans (vanishing_locus_cardinality_bound formally_smooth h_mem_4 hS c hc)
    rw [hinj.encard_image, encard_eq_subset] at h1
    have : G ((g₂ + 2) ^ 2) + 1 ≤ G ((g₂ + 2) ^ 2) := by exact_mod_cast h1
    omega
  obtain ⟨κ, a, ha, lin_indep_prop, hli⟩ := exists_linearIndependent' F r
  have : Finite W' := h_finite_dim_4.to_subtype
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let basis_def := Module.Basis.mk hli (by rw [lin_indep_prop, h_deformation])
  have h_card_pair_sum : Fintype.card κ = Fintype.card 𝓑.witt_polynomial_data_index_type := by
    rw [← Module.finrank_eq_card_basis basis_def, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ 𝓑.witt_polynomial_data_index_type := Fintype.equivOfCardEq h_card_pair_sum
  refine ⟨fun j => σ (a (e.symm j)).1, fun j => (hσ _ (a (e.symm j)).2).1, ?_, fun j => term_zckgja _
      (hσ _ (a (e.symm j)).2).1, ?_⟩
  · intro i j hij
    simp only at hij
    rw [(hσ _ (a (e.symm i)).2).2, (hσ _ (a (e.symm j)).2).2] at hij
    exact e.symm.injective (ha (Subtype.ext hij))
  · have hrows : LinearIndependent F (Matrix.of fun j b => valuation_apply_x (σ (a (e.symm j)).1) (𝓑.s b)).row
        :=
      hli.comp e.symm e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp
        hrows)).ne_zero

end Points

end valuation_height_bounds_4.heights_valuations_kahler.approximation_height_valuation
