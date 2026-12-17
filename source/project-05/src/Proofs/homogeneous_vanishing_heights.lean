module
public import Proofs.structural_transfer
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.TensorProduct.Nontrivial

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.homogeneous_vanishing_height_bounds
open MvPolynomial bounded_height_framework.effective_nullstellensatz_projective TensorProduct

variable (S : number_field_setup) {m : ℕ} {ρ₁ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R T τ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype τ] {p : MvPolynomial τ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : τ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem nonzero_vec_has_nonzero_entry {r : ℕ} {L : Type} [Field L] {x : Fin (r + 1) → L} (hx : x ≠ 0) :
    ∃ o, x o ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (funext h)

private theorem empty_partition_nonzero_vector_has_empty_index {r : ℕ} {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (hΛ : ∀ b, Λ b = ∅) {L : Type}
    [Field L] {x : Fin (r + 1) → L} (hx : x ≠ 0) : has_empty_index Λ x := by
  obtain ⟨o, ho⟩ := nonzero_vec_has_nonzero_entry hx
  exact ⟨o, hΛ o, ho⟩

private theorem nullstellensatz_over_alg_closure {τ κ : Type} [Finite τ] {σ : κ → MvPolynomial τ S.k}
    {q : MvPolynomial τ S.k} (hq : ∀ y : τ → S.E, (∀ i, aeval y (σ i) = 0) → aeval y q = 0)
    {L : Type} [Field L] [Algebra S.k L] {x : τ → L} (hx : ∀ i, aeval x (σ i) = 0) : aeval x q = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : Nontrivial (L ⊗[S.k] S.E) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain S.k L S.E
    (algebraMap S.k L).injective (algebraMap S.k S.E).injective
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (L ⊗[S.k] S.E)
  letI : Field (L ⊗[S.k] S.E ⧸ M) := Ideal.Quotient.field M
  let φ : L →ₐ[S.k] L ⊗[S.k] S.E ⧸ M := (Ideal.Quotient.mkₐ S.k M).comp Algebra.TensorProduct.includeLeft
  let ψ : S.E →ₐ[S.k] L ⊗[S.k] S.E ⧸ M := (Ideal.Quotient.mkₐ S.k M).comp Algebra.TensorProduct.includeRight
  letI : Algebra S.E (L ⊗[S.k] S.E ⧸ M) := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E (L ⊗[S.k] S.E ⧸ M) :=
    IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
  have hφ : ∀ p : MvPolynomial τ S.k, aeval (fun t => φ (x t)) p = φ (aeval x p) := fun p => by
    rw [← AlgHom.comp_apply, comp_aeval]
  let I : Ideal (MvPolynomial τ S.E) := Ideal.span (Set.range fun i => map (algebraMap S.k S.E) (σ i))
  have hmem : map (algebraMap S.k S.E) q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    rw [aeval_map_algebraMap]
    exact hq y fun i => by
      have := hy _ (Ideal.subset_span ⟨i, rfl⟩)
      rwa [aeval_map_algebraMap] at this
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨N, hN⟩ := hmem
  have existence_of_differentiable_determinant_function : I ≤ RingHom.ker (aeval (fun t => φ (x t)) : MvPolynomial τ S.E →ₐ[S.E] L ⊗[S.k] S.E ⧸ M) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rw [aeval_map_algebraMap, hφ, hx i, map_zero]
  have h := existence_of_differentiable_determinant_function hN
  rw [RingHom.mem_ker, map_pow, aeval_map_algebraMap, hφ] at h
  exact (map_eq_zero_iff φ φ.toRingHom.injective).1 (pow_eq_zero_iff'.mp h).1

private theorem homogeneous_vanishing_on_zeros (hΛ : ∀ b, S.ω.Λ b = ∅) {f : MvPolynomial (Fin (S.r + 1)) S.k} {e : ℕ}
    (hf : f.IsHomogeneous e) (h : ∀ P : S.G.pointed_stalk_hom S.E, aeval P.1.rep f = 0) {y : Fin (S.r + 1) → S.E}
    (hy0 : y ≠ 0) (hy : ∀ i, aeval y (S.ρ i) = 0) : aeval y f = 0 := by
  obtain ⟨P, hP⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous hy (empty_partition_nonzero_vector_has_empty_index hΛ hy0)
  obtain ⟨u, hu, hrep⟩ := hP.kernel_eq_image_pi_smul (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)
  have := h P
  rw [hrep, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hf, mul_eq_zero] at this
  exact this.resolve_left (pow_ne_zero _ hu)

theorem equivalent_vanishing_systems (hΛ : ∀ b, S.ω.Λ b = ∅) (h_psi_prop_4 : aeval_scaling_coefficients ρ₁) (h_ih_result_5 : S.homogeneous_ideal_membership_property ρ₁) {L : Type} [Field L]
    [Algebra S.k L] {x : Fin (S.r + 1) → L} (hx : x ≠ 0) :
    (∀ i, aeval x (S.ρ i) = 0) ↔ ∀ i, aeval x (ρ₁ i) = 0 := by
  obtain ⟨o, ho⟩ := nonzero_vec_has_nonzero_entry hx
  constructor
  · intro hρ i
    obtain ⟨e, he⟩ := h_psi_prop_4 i
    have h_cone_admissibility : ∀ P : S.G.pointed_stalk_hom S.E, aeval P.1.rep (ρ₁ i) = 0 :=
      (h_ih_result_5 (ρ₁ i) e he).2 fun j => ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨i, rfl⟩⟩
    have h := nullstellensatz_over_alg_closure S (σ := S.ρ) (q := X o * ρ₁ i) (fun y hy => by
      by_cases hy0 : y = 0
      · simp [hy0]
      · rw [map_mul, homogeneous_vanishing_on_zeros S hΛ he h_cone_admissibility hy0 hy, mul_zero]) hρ
    rw [map_mul, aeval_X, mul_eq_zero] at h
    exact h.resolve_left ho
  · intro h_one_le_rho i
    obtain ⟨e, he⟩ := S.homogeneous i
    obtain ⟨N, hN⟩ := (h_ih_result_5 (S.ρ i) e he).1 (fun P => P.2.1 i) o
    have existence_of_differentiable_determinant_function : Ideal.span (Set.range ρ₁) ≤
        RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.k →ₐ[S.k] L) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      exact h_one_le_rho j
    have h := RingHom.mem_ker.1 (existence_of_differentiable_determinant_function hN)
    rw [map_mul, map_pow, aeval_X, mul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero _ ho)

private def iterated_pderiv_list {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L)
    (p : MvPolynomial (Fin (S.r + 1)) S.k) : L :=
  ∑ l, y l * aeval x (pderiv l p)

private theorem directional_derivative_additive_homogeneous_vanishing_height_bounds_2 {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) {ι : Type}
    (s : Finset ι) (f : ι → MvPolynomial (Fin (S.r + 1)) S.k) :
    iterated_pderiv_list S x y (∑ j ∈ s, f j) = ∑ j ∈ s, iterated_pderiv_list S x y (f j) := by
  simp only [iterated_pderiv_list, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

private theorem directional_derivative_levniz {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L)
    (p q : MvPolynomial (Fin (S.r + 1)) S.k) :
    iterated_pderiv_list S x y (p * q) = iterated_pderiv_list S x y p * aeval x q + aeval x p * iterated_pderiv_list S x y q := by
  simp only [iterated_pderiv_list, pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

theorem transfer_vanishing_pair (h_ih_result_5 : S.homogeneous_ideal_membership_property ρ₁) {L : Type} [Field L] [Algebra S.k L] {x y : Fin (S.r + 1) → L}
    (h : trivial_square_zero_spec ρ₁ x y) : trivial_square_zero_spec S.ρ x y := by
  obtain ⟨hx0, hx⟩ := h
  obtain ⟨o, ho⟩ := nonzero_vec_has_nonzero_entry hx0
  refine ⟨hx0, fun i => ?_⟩
  obtain ⟨e, he⟩ := S.homogeneous i
  obtain ⟨N, hN⟩ := (h_ih_result_5 (S.ρ i) e he).1 (fun P => P.2.1 i) o
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hN
  have h0 : aeval x (X o ^ N * S.ρ i) = 0 := by
    rw [← hc, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul, (hx j).1, mul_zero]
  rw [map_mul, map_pow, aeval_X, mul_eq_zero] at h0
  have h_delta_bound_4 := h0.resolve_left (pow_ne_zero _ ho)
  refine ⟨h_delta_bound_4, ?_⟩
  have h1 : iterated_pderiv_list S x y (X o ^ N * S.ρ i) = 0 := by
    rw [← hc, directional_derivative_additive_homogeneous_vanishing_height_bounds_2]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hd : iterated_pderiv_list S x y (ρ₁ j) = 0 := (hx j).2
    rw [directional_derivative_levniz, (hx j).1, hd, mul_zero, mul_zero, add_zero]
  rw [directional_derivative_levniz, h_delta_bound_4, mul_zero, zero_add, map_pow, aeval_X, mul_eq_zero] at h1
  exact h1.resolve_left (pow_ne_zero _ ho)

private theorem lift_vanishing_to_sum_vars {κ : Type} (σ : κ → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hF : ∀ u v : Fin (S.r + 1) → S.E, u ≠ 0 → v ≠ 0 → (∀ i, aeval u (S.ρ i) = 0) → (∀ i, aeval v (S.ρ i) = 0) →
      (∀ t, aeval (Sum.elim u v) (σ t) = 0) → aeval (Sum.elim u v) F = 0)
    {L : Type} [Field L] [Algebra S.k L] {x y : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : ∀ i, aeval x (S.ρ i) = 0) (hy : ∀ i, aeval y (S.ρ i) = 0) (hσ : ∀ t, aeval (Sum.elim x y) (σ t) = 0) :
    aeval (Sum.elim x y) F = 0 := by
  obtain ⟨a, ha⟩ := nonzero_vec_has_nonzero_entry hx0
  obtain ⟨b, hb⟩ := nonzero_vec_has_nonzero_entry hy0
  let T : (S.ι ⊕ S.ι) ⊕ κ → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k :=
    Sum.elim (Sum.elim (fun i => rename Sum.inl (S.ρ i)) fun i => rename Sum.inr (S.ρ i)) σ
  have h := nullstellensatz_over_alg_closure S (σ := T) (q := X (Sum.inl a) * X (Sum.inr b) * F) (x := Sum.elim x y)
    (fun z hz => by
      obtain ⟨u, v, rfl⟩ : ∃ u v, z = Sum.elim u v :=
        ⟨z ∘ Sum.inl, z ∘ Sum.inr, (Sum.elim_comp_inl_inr z).symm⟩
      have hu : ∀ i, aeval u (S.ρ i) = 0 := fun i => by
        simpa [T, aeval_rename] using hz (Sum.inl (Sum.inl i))
      have boolean_component_weight : ∀ i, aeval v (S.ρ i) = 0 := fun i => by
        simpa [T, aeval_rename] using hz (Sum.inl (Sum.inr i))
      have hs : ∀ t, aeval (Sum.elim u v) (σ t) = 0 := fun t => by simpa [T] using hz (Sum.inr t)
      by_cases hu0 : u = 0
      · simp [hu0]
      by_cases cons_le_sum_pairs : v = 0
      · simp [cons_le_sum_pairs]
      rw [map_mul, hF u v hu0 cons_le_sum_pairs hu boolean_component_weight hs, mul_zero])
    (by
      rintro ((i | i) | t)
      · simpa [T, aeval_rename] using hx i
      · simpa [T, aeval_rename] using hy i
      · simpa [T] using hσ t)
  rw [map_mul, map_mul, aeval_X, aeval_X, Sum.elim_inl, Sum.elim_inr] at h
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero ha hb)

private theorem proportional_vectors_same_projective_point {r : ℕ} {L : Type} [Field L] {v w : Fin (r + 1) → L} (boolean_component_weight : v ≠ 0) (hw : w ≠ 0)
    (h : ∀ a b, v a * w b = v b * w a) : Projectivization.mk L v boolean_component_weight = Projectivization.mk L w hw := by
  obtain ⟨l, hl⟩ := nonzero_vec_has_nonzero_entry hw
  refine (Projectivization.mk_eq_mk_iff' L v w boolean_component_weight hw).2 ⟨v l / w l, funext fun c => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, h l c, mul_div_assoc, div_self hl, mul_one]

private def predicate_equiv (hΛ : ∀ b, S.ω.Λ b = ∅) (h_psi_prop_4 : aeval_scaling_coefficients ρ₁) (h_ih_result_5 : S.homogeneous_ideal_membership_property ρ₁) (ω₁ : gluing_data_structure_derivation_height_main ρ₁)
    (h_lambda1 : ∀ b, ω₁.Λ b = ∅) (L : Type) [Field L] [Algebra S.k L] : S.ω.pointed_stalk_hom L ≃ ω₁.pointed_stalk_hom L where
  toFun P := ⟨P.1, (equivalent_vanishing_systems S hΛ h_psi_prop_4 h_ih_result_5 P.1.rep_nonzero).1 P.2.1, empty_partition_nonzero_vector_has_empty_index h_lambda1 P.1.rep_nonzero⟩
  invFun P := ⟨P.1, (equivalent_vanishing_systems S hΛ h_psi_prop_4 h_ih_result_5 P.1.rep_nonzero).2 P.2.1, empty_partition_nonzero_vector_has_empty_index hΛ P.1.rep_nonzero⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem existence_of_polynomial_model (hΛ : ∀ b, S.ω.Λ b = ∅) (h_psi_prop_4 : aeval_scaling_coefficients ρ₁) (h_ih_result_5 : S.homogeneous_ideal_membership_property ρ₁) {n : ℕ}
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (analyticity_hyp : ∀ (P Q : S.G.pointed_stalk_hom S.E) x y, P.compatibility_condition_extension_data_boundedness x → Q.compatibility_condition_extension_data_boundedness y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim x y) (law j l))
    (ω₁ : gluing_data_structure_derivation_height_main ρ₁) (h_lambda1 : ∀ b, ω₁.Λ b = ∅) (κ : Fin ω₁.g → Fin S.ω.g → S.k)
    (hκ : ∀ (L : Type) [Field L] [Algebra S.k L] (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → L), ω₁.base_point_condition o x →
      ∀ a (D : Derivation S.k L L), ω₁.gen_element_of_index_schanuel_main_existence a o x D = ∑ a', algebraMap S.k L (κ a a') * S.ω.gen_element_of_index_schanuel_main_existence a' o x D) :
    ∃ (G₁ : ω₁.group_structure_data) (e : S.G.pointed_stalk_hom S.E ≃+ G₁.pointed_stalk_hom S.E),
      (∀ p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k → Prop, (∀ j l, p (law j l)) → ∀ j l, p (G₁.law j l)) ∧
      ∀ P x, (e P).compatibility_condition_extension_data_boundedness x ↔ P.compatibility_condition_extension_data_boundedness x := by
  let perm_cond_apply := predicate_equiv S hΛ h_psi_prop_4 h_ih_result_5 ω₁ h_lambda1
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ {L : Type} [Field L] [Algebra S.k L] {x : Fin (S.r + 1) → L}, x ≠ 0 →
      (∀ i, aeval x (ρ₁ i) = 0) → ∀ i, aeval x (S.ρ i) = 0 := fun hx h => (equivalent_vanishing_systems S hΛ h_psi_prop_4 h_ih_result_5 hx).2 h
  have h_point_eq : ∀ {u : Fin (S.r + 1) → S.E}, u ≠ 0 → (∀ i, aeval u (S.ρ i) = 0) → ∃ P : S.G.pointed_stalk_hom S.E, P.compatibility_condition_extension_data_boundedness u :=
    fun hu0 hu => gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous hu (empty_partition_nonzero_vector_has_empty_index hΛ hu0)
  have h_det_formula : ∀ {L : Type} [Field L] [Algebra S.k L] (P Q : S.G.pointed_stalk_hom L) (x y : Fin (S.r + 1) → L), P.compatibility_condition_extension_data_boundedness x →
      Q.compatibility_condition_extension_data_boundedness y → ∀ j j' a b, aeval (Sum.elim x y) (law j a * S.G.law j' b - law j b * S.G.law j' a) = 0 := by
    intro L _ _ P Q x y hx hy j j' a b
    refine lift_vanishing_to_sum_vars S (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) ?_
      hx.ne_zero_of_equiv hy.ne_zero_of_equiv (hx.system_aeval_vanishing S.homogeneous) (hy.system_aeval_vanishing S.homogeneous) (fun t => t.elim)
    intro u v hu0 cons_le_sum_pairs hu boolean_component_weight _
    obtain ⟨P', hP'⟩ := h_point_eq hu0 hu
    obtain ⟨Q', hQ'⟩ := h_point_eq cons_le_sum_pairs boolean_component_weight
    simp only [map_sub, map_mul]
    by_cases hV : ∀ l, aeval (Sum.elim u v) (law j l) = 0
    · rw [hV a, hV b]; ring
    by_cases hW : ∀ l, aeval (Sum.elim u v) (S.G.law j' l) = 0
    · rw [hW a, hW b]; ring
    push Not at hV hW
    obtain ⟨l, hl⟩ := hV
    obtain ⟨l', hl'⟩ := hW
    have h1 := (analyticity_hyp P' Q' u v hP' hQ').2 j l hl
    have h2 := S.G.sound S.E P' Q' u v hP' hQ' j' l' hl'
    obtain ⟨c, -, hc⟩ := h1.kernel_eq_image_pi_smul h2
    have hca := congrFun hc a
    have hcb := congrFun hc b
    simp only [Pi.smul_apply, smul_eq_mul] at hca hcb
    rw [hca, hcb]
    ring
  let grp : ∀ (L : Type) [Field L] [Algebra S.k L], AddCommGroup (ω₁.pointed_stalk_hom L) := fun L _ _ =>
    @Equiv.addCommGroup _ _ (perm_cond_apply L).symm (S.G.group L)
  refine ⟨{ group := grp, n := n, law := law, complete := ?_, sound := ?_, invariant := ?_ },
    { toEquiv := perm_cond_apply S.E, map_add' := fun _ _ => rfl }, fun p hp j l => hp j l, fun _ _ => Iff.rfl⟩
  · intro L _ _ P Q x y hx hy
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    have h := lift_vanishing_to_sum_vars S (fun j_invariant_like : Fin n × Fin (S.r + 1) => law j_invariant_like.1 j_invariant_like.2) (F := 1)
      (fun u v hu0 cons_le_sum_pairs hu boolean_component_weight hs => by
        obtain ⟨P', hP'⟩ := h_point_eq hu0 hu
        obtain ⟨Q', hQ'⟩ := h_point_eq cons_le_sum_pairs boolean_component_weight
        obtain ⟨j, l, hjl⟩ := (analyticity_hyp P' Q' u v hP' hQ').1
        exact absurd (hs (j, l)) hjl)
      hx.ne_zero_of_equiv hy.ne_zero_of_equiv (house_zero_eq_zero_house_function_and_theta_polynomials hx.ne_zero_of_equiv (hx.system_aeval_vanishing h_psi_prop_4)) (house_zero_eq_zero_house_function_and_theta_polynomials hy.ne_zero_of_equiv (hy.system_aeval_vanishing h_psi_prop_4))
      fun j_invariant_like => kernel_nonzero j_invariant_like.1 j_invariant_like.2
    simp at h
  · intro L _ _ P Q x y hx hy j l hjl
    have hx' : ((perm_cond_apply L).symm P).compatibility_condition_extension_data_boundedness x := hx
    have hy' : ((perm_cond_apply L).symm Q).compatibility_condition_extension_data_boundedness y := hy
    obtain ⟨j', l', j_le_t_len⟩ := S.G.complete L ((perm_cond_apply L).symm P) ((perm_cond_apply L).symm Q) x y hx' hy'
    have hW := S.G.sound L ((perm_cond_apply L).symm P) ((perm_cond_apply L).symm Q) x y hx' hy' j' l' j_le_t_len
    have cons_le_sum_pairs : (fun l => aeval (Sum.elim x y) (law j l)) ≠ 0 := fun h0 => hjl (congrFun h0 l)
    refine ⟨cons_le_sum_pairs, (proportional_vectors_same_projective_point cons_le_sum_pairs hW.ne_zero_of_equiv fun a b => ?_).trans hW.2⟩
    have := h_det_formula _ _ x y hx' hy' j j' a b
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact this
  · intro L _ _ P Q x y z o o' h_compat_residue hx hy hz hypothesis_x h_y_ge_o h_intro_var_34 a D
    have opaque_X_property_from_group_data : ∀ {o} {w : Fin (S.r + 1) → L}, ω₁.base_point_condition o w → S.ω.base_point_condition o w := fun {o w} h =>
      ⟨hΛ o, h.2.1, house_zero_eq_zero_house_function_and_theta_polynomials (fun h0 => zero_ne_one ((congrFun h0 o).symm.trans h.2.1)) h.2.2⟩
    have hx' : ((perm_cond_apply L).symm P).compatibility_condition_extension_data_boundedness x := hx
    have hy' : ((perm_cond_apply L).symm Q).compatibility_condition_extension_data_boundedness y := hy
    have hz' : ((S.G.group L).sub ((perm_cond_apply L).symm P) ((perm_cond_apply L).symm Q)).compatibility_condition_extension_data_boundedness z := hz
    rw [hκ L h_compat_residue z h_intro_var_34, hκ L o x hypothesis_x, hκ L o' y h_y_ge_o, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← mul_sub, S.G.invariant L _ _ x y z o o' h_compat_residue hx' hy' hz' (opaque_X_property_from_group_data hypothesis_x) (opaque_X_property_from_group_data h_y_ge_o) (opaque_X_property_from_group_data h_intro_var_34) a' D]

end valuation_height_bounds_4.derivation_height_main.homogeneous_vanishing_height_bounds
