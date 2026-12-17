module

public import Proofs.integral_covering_existence

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties.degree_bound_rational_evaluation

open bounded_height_framework.V.extended_scheme_height_properties MvPolynomial NumberField Module bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P)
    (hg : g ≤ g') : bounded_height_number_field_structure g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem eval_vanishes_monotone {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F}
    (h : bounded_algebraic_dependence e t) (he : e ≤ e') : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hb he, hz⟩

theorem evaluation_divisibility_monotone {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hg

theorem constant_one_genericity {σ : Type} (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_one]; exact Nat.zero_le _, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ).support = {0} from support_one]
  simpa using Nat.one_le_two_pow

theorem rename_preserves_coeff_sum_degree_bound_rational_evaluation {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab =>
    Finsupp.mapDomain_injective hf hab]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

theorem invariant_under_equiv_aeval_homogeneous_invariance {τ τ' K : Type} [CommRing K] (e : τ' ≃ τ) {y : τ → K}
    {x : K} {g : ℕ} (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH (rename_injective _ hinj (by simpa using h0)),
    ⟨(totalDegree_rename_le _ _).trans hb.1, (rename_preserves_coeff_sum_degree_bound_rational_evaluation hinj H).le.trans hb.2⟩, ?_⟩
  rw [aeval_rename]
  convert hz using 3
  funext o
  cases o <;> simp

theorem coeff_natAbs_sum_mul_X_eq {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => by simp [coeff_mul_X]

theorem multiply_by_product_preserves_coeff_sum {σ : Type} (P : MvPolynomial σ ℤ) {n : ℕ} (j : Fin n → σ)
    (s : Finset (Fin n)) :
    ∑ a ∈ (P * ∏ l ∈ s, X (j l)).support, ((P * ∏ l ∈ s, X (j l)).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, show P * (X (j a) * ∏ l ∈ s, X (j l)) =
      (P * ∏ l ∈ s, X (j l)) * X (j a) by ring, coeff_natAbs_sum_mul_X_eq, ih]

theorem multiply_by_power_preserves_coeff_sum {σ : Type} (P : MvPolynomial σ ℤ) {n : ℕ}
    (j : Fin n → σ) (m : ℕ) :
    ∑ a ∈ (P * (∏ l, X (j l)) ^ m).support, ((P * (∏ l, X (j l)) ^ m).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, multiply_by_product_preserves_coeff_sum, ih]

theorem product_of_variables_total_degree_bound {σ : Type} {n : ℕ} (j : Fin n → σ) (s : Finset (Fin n)) :
    (∏ l ∈ s, (X (j l) : MvPolynomial σ ℤ)).totalDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    omega

theorem degree_bound_after_monomial_multiplication {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P)
    {n : ℕ} (j : Fin n → σ) (m : ℕ) : bounded_height_number_field_structure (g + m * n) (P * (∏ l, X (j l)) ^ m) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.1 ((totalDegree_pow _ _).trans ?_)), ?_⟩
  · have := product_of_variables_total_degree_bound j Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact Nat.mul_le_mul_left m this
  · rw [multiply_by_power_preserves_coeff_sum]
    exact h.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))

theorem monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have h2 := hG.2 b
  omega

theorem sum_le_lift {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    a + b ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 c
  have h3 : 2 * c ≤ (c + 2) ^ 2 := by nlinarith
  omega

theorem product_le_growth_function {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    a * b ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 c
  have h3 : a * b ≤ (c + 2) ^ 2 := by
    calc a * b ≤ c * c := Nat.mul_le_mul ha hb
      _ ≤ (c + 2) ^ 2 := by nlinarith
  omega

theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hd : ∀ c, c ≤ G^[d] c := by
    intro c
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact (ih (Nat.le_add_right _ _)).trans (monotone_growth_bound hG _)
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hb.trans (hd b'))

abbrev support_subtype {ι K : Type} [Zero K] (w : ι → K) : Type := {i // w i ≠ 0}

def pad_with_one {ι K L : Type} [Fintype ι] [Zero K] [One L] (w : ι → K) (w' : ι → L) :
    Fin (Nat.card (support_subtype w) + 1) → L :=
  Fin.cons 1 fun j => w' ((Finite.equivFin (support_subtype w)).symm j).1

def support_index_succ {ι K : Type} [Fintype ι] [Zero K] (w : ι → K) (i : ι) (h : w i ≠ 0) :
    Fin (Nat.card (support_subtype w) + 1) :=
  ((Finite.equivFin (support_subtype w)) ⟨i, h⟩).succ

theorem pad_with_one_at_support {ι K L : Type} [Fintype ι] [Zero K] [One L] (w : ι → K) (w' : ι → L)
    (i : ι) (h : w i ≠ 0) : pad_with_one w w' (support_index_succ w i h) = w' i := by
  simp only [pad_with_one, support_index_succ, Fin.cons_succ, Equiv.symm_apply_apply]

theorem pad_with_one_nonzero {ι K : Type} [Fintype ι] [Field K] (w : ι → K) (j) :
    pad_with_one w w j ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [pad_with_one]
  · simp only [pad_with_one, Fin.cons_succ]
    exact ((Finite.equivFin (support_subtype w)).symm j).2

theorem gen_pad_with_one_eq_gen {ι K : Type} [Fintype ι] [Field K] [CharZero K] (w : ι → K) :
    gen (pad_with_one w w) = gen w := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [pad_with_one, Fin.cons_zero]
      exact (IntermediateField.adjoin ℚ (Set.range w)).one_mem
    · simp only [pad_with_one, Fin.cons_succ]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    by_cases h : w i = 0
    · rw [h]
      exact zero_mem _
    · rw [← pad_with_one_at_support w w i h]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩

def pair_instance_from_basis {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (w : ι → K)
    (hw : gen w = ⊤) {n : ℕ} (shift_deriv : Basis (Fin n) K (Derivation ℚ K K)) : Pair where
  K := K
  M := Nat.card (support_subtype w)
  x := pad_with_one w w
  x_zero := Fin.cons_zero _ _
  x_ne := pad_with_one_nonzero w
  adjoin_eq_top_4 := (gen_pad_with_one_eq_gen w).trans hw
  n := n
  shift_deriv := shift_deriv
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

theorem pair_M_bounded_by_card {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (w : ι → K)
    (hw : gen w = ⊤) {n : ℕ} (shift_deriv : Basis (Fin n) K (Derivation ℚ K K)) :
    (pair_instance_from_basis w hw shift_deriv).M ≤ Fintype.card ι :=
  (Finite.card_subtype_le _).trans (Nat.card_eq_fintype_card).le

theorem pair_vanishes {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (w : ι → K) (hw : gen w = ⊤) {n : ℕ} (shift_deriv : Basis (Fin n) K (Derivation ℚ K K)) {F : Type}
    [Field F] [NumberField F] (y : Fin ((pair_instance_from_basis w hw shift_deriv).M + 1) → F) :
    (pair_instance_from_basis w hw shift_deriv).height_from_valuations y = 0 := by
  unfold Pair.height_from_valuations
  have h : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), ¬ (∀ j, ∃ b,
      v.valuation F (aeval y ((pair_instance_from_basis w hw shift_deriv).g j)) <
        v.valuation F (y b) ^ (pair_instance_from_basis w hw shift_deriv).deg j) := by
    intro v frame_derivative_formula
    obtain ⟨b, hb⟩ := frame_derivative_formula ⟨0, by simp [pair_instance_from_basis]⟩
    have h1 : aeval y ((pair_instance_from_basis w hw shift_deriv).g ⟨0, by simp [pair_instance_from_basis]⟩) = 1 := map_one _
    rw [h1, map_one] at hb
    simp [pair_instance_from_basis] at hb
  rw [finsum_eq_zero_of_forall_eq_zero fun v => ?_, zero_div]
  have : IsEmpty _ := ⟨h v⟩
  exact finsum_of_isEmpty _

theorem preserved_under_padding {ι K F : Type} [Fintype ι] [Field K] [Field F] {w : ι → K}
    {w' : ι → F} (h : zero_preserving_map w w') : zero_preserving_map (pad_with_one w w) (pad_with_one w w') := by
  intro f hf
  have key : ∀ {R : Type} [CommRing R] (v : ι → R), pad_with_one w v =
      fun j => aeval v ((Fin.cons 1 fun j => X ((Finite.equivFin (support_subtype w)).symm j).1 :
        Fin (Nat.card (support_subtype w) + 1) → MvPolynomial ι ℤ) j) := by
    intro R _ v
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [pad_with_one]
  rw [key] at hf ⊢
  rw [← aeval_bind₁] at hf ⊢
  exact h _ hf

theorem log_height_bound_by_padded {ι K F κ : Type} [Fintype ι] [Finite κ] [Field K] [Field F]
    [NumberField F] (w : ι → K) (w' : ι → F) (v : κ → F)
    (frame_derivative_formula : ∀ l, v l ≠ 0 → ∃ i, ∃ _ : w i ≠ 0, v l = w' i) :
    Height.logHeight v ≤ Height.logHeight (pad_with_one w w') := by
  rw [Height.logHeight_eq_logHeight_restrict_support v]
  have hc : ∀ l : Function.support v, ∃ j, v l.1 = pad_with_one w w' j := by
    intro l
    obtain ⟨i, hi, e⟩ := frame_derivative_formula l.1 l.2
    exact ⟨support_index_succ w i hi, by rw [pad_with_one_at_support, e]⟩
  choose f hf using hc
  have hvf : (fun l : Function.support v => v l.1) = pad_with_one w w' ∘ f := funext hf
  rw [hvf]
  exact Height.logHeight_comp_le f _

theorem variable_vanishes_iff_in_ideal {k : Type} [Field k] (V : projective_scheme_data k) (i : Fin (V.M + 1)) :
    V.mv_polynomial_var_image i = 0 ↔ X i ∈ V.ideal := by
  rw [projective_scheme_data.mv_polynomial_var_image, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem adjoin_element_generates {k : Type} [Field k] [NumberField k] (V : projective_scheme_data k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    gen (ratio_map V θ hb) = ⊤ := by
  set w := ratio_map V θ hb with hw
  have hb' : V.mv_polynomial_var_image b ≠ 0 := fun h => hb ((variable_vanishes_iff_in_ideal V b).1 h)
  have hk : ∀ c : k, algebraMap k V.adjoin_y_gamma c ∈ gen w := by
    intro c
    have hle : IntermediateField.adjoin ℚ {θ} ≤
        (gen w).comap (algebraMap k V.adjoin_y_gamma).toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    rw [hθ] at hle
    exact hle IntermediateField.mem_top
  let channel_compatible : IntermediateField k V.adjoin_y_gamma := (gen w).toSubfield.toIntermediateField hk
  have hle : V.adjoin_y_gamma ≤ channel_compatible.map V.adjoin_y_gamma.val := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro y ⟨i, j, hj, rfl⟩
    have hj' : V.mv_polynomial_var_image j ≠ 0 := fun h => hj ((variable_vanishes_iff_in_ideal V j).1 h)
    refine ⟨w (some i) / w (some j), ?_, ?_⟩
    · change _ ∈ gen w
      exact div_mem (IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩)
        (IntermediateField.subset_adjoin ℚ _ ⟨some j, rfl⟩)
    · change ((w (some i) / w (some j) : V.adjoin_y_gamma) : V.homogeneous_fraction_ring) = _
      rw [IntermediateField.coe_div]
      change V.mv_polynomial_var_image i / V.mv_polynomial_var_image b / (V.mv_polynomial_var_image j / V.mv_polynomial_var_image b) = V.mv_polynomial_var_image i / V.mv_polynomial_var_image j
      field_simp
  rw [eq_top_iff]
  intro a _
  obtain ⟨a', ha', he⟩ := hle a.2
  have : a' = a := Subtype.ext he
  rw [← this]
  exact ha'

theorem quotient_var_vanishes_iff_in_ideal {k : Type} [Field k] (V : projective_scheme_data k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) (i : Fin (V.M + 1)) :
    ratio_map V θ hb (some i) = 0 ↔ X i ∈ V.ideal := by
  have hb' : V.mv_polynomial_var_image b ≠ 0 := fun h => hb ((variable_vanishes_iff_in_ideal V b).1 h)
  have key : ((ratio_map V θ hb (some i) : V.adjoin_y_gamma) : V.homogeneous_fraction_ring) =
      V.mv_polynomial_var_image i / V.mv_polynomial_var_image b := rfl
  rw [← variable_vanishes_iff_in_ideal V i, ← ZeroMemClass.coe_eq_zero, key, div_eq_zero_iff, or_iff_left hb']

theorem ring_hom_commutes_with_aeval_derivation_aeval_identities {σ S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (g : σ → S)
    (p : MvPolynomial σ ℤ) : φ (aeval g p) = aeval (fun i => φ (g i)) p := by
  rw [map_aeval, RingHom.ext_int (φ.comp (algebraMap ℤ S)) (algebraMap ℤ T)]
  rfl

section Evaluation

variable {k : Type} [Field k] (V : projective_scheme_data k)

noncomputable def quotient_eval_map : MvPolynomial (Fin (V.M + 1)) k →+* V.homogeneous_fraction_ring :=
  (algebraMap (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.homogeneous_fraction_ring).comp
    (Ideal.Quotient.mk V.ideal)

theorem quotient_eval_map_eq_zero_iff (P : MvPolynomial (Fin (V.M + 1)) k) :
    quotient_eval_map V P = 0 ↔ P ∈ V.ideal := by
  rw [quotient_eval_map, RingHom.comp_apply,
    map_eq_zero_iff _ (IsFractionRing.injective _ V.homogeneous_fraction_ring), Ideal.Quotient.eq_zero_iff_mem]

theorem quotient_eval_map_const (c : k) : quotient_eval_map V (C c) = algebraMap k V.homogeneous_fraction_ring c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.homogeneous_fraction_ring,
    ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
  rfl

variable {F : Type} [Field F] [Algebra k F]

theorem quotient_eval_map_nonzero_of_aeval_nonzero {x : Fin (V.M + 1) → F} (hx : V.is_cone_point x)
    {Q : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) : quotient_eval_map V Q ≠ 0 :=
  fun h => hQ (hx.2 Q ((quotient_eval_map_eq_zero_iff V Q).1 h))

theorem quotient_ratio_eq_implies_aeval_ratio_eq {x : Fin (V.M + 1) → F} (hx : V.is_cone_point x)
    {P Q P' Q' : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) (hQ' : aeval x Q' ≠ 0)
    (h : quotient_eval_map V P / quotient_eval_map V Q = quotient_eval_map V P' / quotient_eval_map V Q') :
    aeval x P / aeval x Q = aeval x P' / aeval x Q' := by
  rw [div_eq_div_iff (quotient_eval_map_nonzero_of_aeval_nonzero V hx hQ) (quotient_eval_map_nonzero_of_aeval_nonzero V hx hQ'), ← map_mul,
    ← map_mul, ← sub_eq_zero, ← map_sub, quotient_eval_map_eq_zero_iff] at h
  rw [div_eq_div_iff hQ hQ', ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact hx.2 _ h

noncomputable def rational_function_subring_degree_bound_rational_evaluation (x : Fin (V.M + 1) → F) (hx : V.is_cone_point x) :
    Subring V.homogeneous_fraction_ring where
  carrier := {f | ∃ P Q : MvPolynomial (Fin (V.M + 1)) k, aeval x Q ≠ 0 ∧
    f = quotient_eval_map V P / quotient_eval_map V Q}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ',
      by rw [map_mul, map_mul, mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [div_add_div _ _ (quotient_eval_map_nonzero_of_aeval_nonzero V hx hQ) (quotient_eval_map_nonzero_of_aeval_nonzero V hx hQ')]
    simp only [map_add, map_mul]
  neg_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩

noncomputable def eval_poly_at_point_lift_preservation_main_theorems (x : Fin (V.M + 1) → F) (f : V.homogeneous_fraction_ring) : F := by
  classical
  exact if h : ∃ P Q : MvPolynomial (Fin (V.M + 1)) k, aeval x Q ≠ 0 ∧
      f = quotient_eval_map V P / quotient_eval_map V Q then
    aeval x h.choose / aeval x h.choose_spec.choose else 0

theorem eval_rational_function_on_quotient {x : Fin (V.M + 1) → F} (hx : V.is_cone_point x)
    {P Q : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) :
    eval_poly_at_point_lift_preservation_main_theorems V x (quotient_eval_map V P / quotient_eval_map V Q) = aeval x P / aeval x Q := by
  have h : ∃ P' Q' : MvPolynomial (Fin (V.M + 1)) k, aeval x Q' ≠ 0 ∧
      quotient_eval_map V P / quotient_eval_map V Q = quotient_eval_map V P' / quotient_eval_map V Q' := ⟨P, Q, hQ, rfl⟩
  unfold eval_poly_at_point_lift_preservation_main_theorems
  split_ifs with h'
  · exact quotient_ratio_eq_implies_aeval_ratio_eq V hx h'.choose_spec.choose_spec.1 hQ h'.choose_spec.choose_spec.2.symm
  · exact absurd h h'

noncomputable def ring_hom_from_pq (x : Fin (V.M + 1) → F) (hx : V.is_cone_point x) :
    rational_function_subring_degree_bound_rational_evaluation V x hx →+* F where
  toFun f := eval_poly_at_point_lift_preservation_main_theorems V x f
  map_one' := by
    have h := eval_rational_function_on_quotient V hx (P := 1) (Q := 1) (by simp)
    simpa using h
  map_zero' := by
    have h := eval_rational_function_on_quotient V hx (P := 0) (Q := 1) (by simp)
    simpa using h
  map_mul' := by
    rintro ⟨_, P, Q, hQ, rfl⟩ ⟨_, P', Q', hQ', rfl⟩
    have h_transpose_mul_inv : aeval x (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
    change eval_poly_at_point_lift_preservation_main_theorems V x (quotient_eval_map V P / quotient_eval_map V Q * (quotient_eval_map V P' / quotient_eval_map V Q'))
      = eval_poly_at_point_lift_preservation_main_theorems V x (quotient_eval_map V P / quotient_eval_map V Q) *
        eval_poly_at_point_lift_preservation_main_theorems V x (quotient_eval_map V P' / quotient_eval_map V Q')
    rw [← mul_div_mul_comm, ← map_mul, ← map_mul, eval_rational_function_on_quotient V hx h_transpose_mul_inv, eval_rational_function_on_quotient V hx hQ,
      eval_rational_function_on_quotient V hx hQ', map_mul, map_mul, mul_div_mul_comm]
  map_add' := by
    rintro ⟨_, P, Q, hQ, rfl⟩ ⟨_, P', Q', hQ', rfl⟩
    have h_transpose_mul_inv : aeval x (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
    change eval_poly_at_point_lift_preservation_main_theorems V x (quotient_eval_map V P / quotient_eval_map V Q + quotient_eval_map V P' / quotient_eval_map V Q')
      = eval_poly_at_point_lift_preservation_main_theorems V x (quotient_eval_map V P / quotient_eval_map V Q) +
        eval_poly_at_point_lift_preservation_main_theorems V x (quotient_eval_map V P' / quotient_eval_map V Q')
    rw [div_add_div _ _ (quotient_eval_map_nonzero_of_aeval_nonzero V hx hQ) (quotient_eval_map_nonzero_of_aeval_nonzero V hx hQ'), ← map_mul,
      ← map_mul, ← map_mul, ← map_add, eval_rational_function_on_quotient V hx h_transpose_mul_inv, eval_rational_function_on_quotient V hx hQ,
      eval_rational_function_on_quotient V hx hQ', div_add_div _ _ hQ hQ', map_add, map_mul, map_mul, map_mul]

theorem rational_function_eval_ring_hom_apply {x : Fin (V.M + 1) → F} (hx : V.is_cone_point x)
    (P Q : MvPolynomial (Fin (V.M + 1)) k) (hQ : aeval x Q ≠ 0) :
    ring_hom_from_pq V x hx ⟨quotient_eval_map V P / quotient_eval_map V Q, P, Q, hQ, rfl⟩ = aeval x P / aeval x Q :=
  eval_rational_function_on_quotient V hx hQ

end Evaluation

theorem divided_difference_is_regular_at_point {k : Type} [Field k] (V : projective_scheme_data k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {F : Type} [Field F] [Algebra k F]
    (x : Fin (V.M + 1) → F) (hx : V.is_cone_point x) (hxb : x b ≠ 0) :
    zero_preserving_map (ratio_map V θ hb) (fun o => o.elim (algebraMap k F θ) fun i => x i / x b) := by
  intro f hf
  have h1 : aeval x (1 : MvPolynomial (Fin (V.M + 1)) k) ≠ 0 := by simp
  have h_witness_114 : aeval x (X b : MvPolynomial (Fin (V.M + 1)) k) ≠ 0 := by simpa using hxb
  let z : Option (Fin (V.M + 1)) → rational_function_subring_degree_bound_rational_evaluation V x hx := fun o => o.elim
    ⟨quotient_eval_map V (C θ) / quotient_eval_map V 1, C θ, 1, h1, rfl⟩
    fun i => ⟨quotient_eval_map V (X i) / quotient_eval_map V (X b), X i, X b, h_witness_114, rfl⟩
  have hz : ∀ o, (rational_function_subring_degree_bound_rational_evaluation V x hx).subtype (z o) =
      (V.adjoin_y_gamma.val : V.adjoin_y_gamma →+* V.homogeneous_fraction_ring) (ratio_map V θ hb o) := by
    rintro (_ | i)
    · change quotient_eval_map V (C θ) / quotient_eval_map V 1 = _
      rw [quotient_eval_map_const, map_one, div_one]
      rfl
    · rfl
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ o, ring_hom_from_pq V x hx (z o) = o.elim (algebraMap k F θ) fun i => x i / x b := by
    rintro (_ | i)
    · change ring_hom_from_pq V x hx ⟨quotient_eval_map V (C θ) / quotient_eval_map V 1, C θ, 1, h1, rfl⟩ = _
      rw [rational_function_eval_ring_hom_apply V hx _ _ h1]
      simp
    · change ring_hom_from_pq V x hx ⟨quotient_eval_map V (X i) / quotient_eval_map V (X b), X i, X b, h_witness_114, rfl⟩ = _
      rw [rational_function_eval_ring_hom_apply V hx _ _ h_witness_114]
      simp
  have h2 := ring_hom_commutes_with_aeval_derivation_aeval_identities (V.adjoin_y_gamma.val : V.adjoin_y_gamma →+* V.homogeneous_fraction_ring)
    (ratio_map V θ hb) f
  have h3 := ring_hom_commutes_with_aeval_derivation_aeval_identities (rational_function_subring_degree_bound_rational_evaluation V x hx).subtype z f
  rw [show (fun i => (rational_function_subring_degree_bound_rational_evaluation V x hx).subtype (z i)) =
    fun i => (V.adjoin_y_gamma.val : V.adjoin_y_gamma →+* V.homogeneous_fraction_ring) (ratio_map V θ hb i) from
      funext hz, ← h2, hf, map_zero] at h3
  have house_zero_eq_zero_house_function_and_theta_polynomials : aeval z f = 0 := Subtype.ext h3
  have eval_one_neg_three_sum_twelve := ring_hom_commutes_with_aeval_derivation_aeval_identities (ring_hom_from_pq V x hx) z f
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, map_zero] at eval_one_neg_three_sum_twelve
  rw [show (fun o : Option (Fin (V.M + 1)) => o.elim (algebraMap k F θ) fun i => x i / x b) =
    fun i => ring_hom_from_pq V x hx (z i) from funext fun o => (homogeneous_form_eval_diophantine_approximation_main_2 o).symm]
  exact eval_one_neg_three_sum_twelve.symm


end bounded_height_framework.V.extended_scheme_height_properties.degree_bound_rational_evaluation
