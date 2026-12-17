module
public import Proofs.arithmetic_equidistribution_2
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry CategoryTheory NumberField Module TopologicalSpace bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

namespace valuation_approximation_partition_unity

private theorem eval_vanishes_monotone {e e' : ℕ} {ι F : Type} [CommRing F] {t : ι → F} (h : bounded_algebraic_dependence e t)
    (he : e ≤ e') : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, ht⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hc.trans (Nat.pow_le_pow_right two_pos he)⟩, ht⟩

private theorem finite_set_of_polynomials_with_property (n e : ℕ) : {H : MvPolynomial (Fin n) ℤ | bounded_height_number_field_structure e H}.Finite := by
  classical
  let S : Finset (Fin n →₀ ℕ) := (Finset.univ : Finset (Fin n → Fin (e + 1))).image
    fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have hS : ∀ H : MvPolynomial (Fin n) ℤ, bounded_height_number_field_structure e H → ∀ m ∈ H.support, m ∈ S := by
    intro H hH m hm
    refine Finset.mem_image.2 ⟨fun i => ⟨m i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · exact ((MvPolynomial.le_degreeOf_of_mem_support i hm).trans
        (MvPolynomial.degreeOf_le_totalDegree H i)).trans hH.1
    · ext i
      simp
  have hc : ∀ H : MvPolynomial (Fin n) ℤ, bounded_height_number_field_structure e H → ∀ m, |H.coeff m| ≤ 2 ^ e := by
    intro H hH m
    by_cases hm : m ∈ H.support
    · have h1 : (H.coeff m).natAbs ≤ 2 ^ e :=
        (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hH.2
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    · rw [MvPolynomial.notMem_support_iff.1 hm, abs_zero]
      positivity
  let φ : MvPolynomial (Fin n) ℤ → S → ℤ := fun H m => H.coeff m
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : S => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨H, hH, rfl⟩
    exact Set.mem_univ_pi.2 fun m => abs_le.1 (hc H hH m)
  · intro H hH H' h_apply_27 h
    ext m
    by_cases hm : m ∈ S
    · exact congrFun h ⟨m, hm⟩
    · rw [MvPolynomial.notMem_support_iff.1 fun h' => hm (hS H hH m h'),
        MvPolynomial.notMem_support_iff.1 fun h' => hm (hS H' h_apply_27 m h')]

private theorem exists_doubling_bound (h_intro_var2 : dual_basis_prop) {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {q s : ℕ}
    (𝒜 : V.extended_polynomial_valuation_conditions q s) : ∃ g, 𝒜.has_nat_size g := by
  choose e he using fun i j => (h_intro_var2 k V 𝒜.τ 𝒜.independent).1 (𝒜.t i j)
  refine ⟨q + s + ∑ i, ∑ j, e i j, by omega, fun i j => eval_vanishes_monotone (he i j) ?_⟩
  calc e i j ≤ ∑ j, e i j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, e i j :=
      Finset.single_le_sum (f := fun i => ∑ j, e i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ _ := by omega

private theorem closed_subvariety_avoids_bad_polynomials (complement_exists : proper_closed_generic_point_regularity) {k : Type} [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k)
    {n : ℕ} (τ : Fin n → V.K) (hτ : AlgebraicIndependent ℚ τ) (e : ℕ) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ x ∉ Z, ∀ H : MvPolynomial (Fin n) ℤ, H ≠ 0 → bounded_height_number_field_structure e H → regular_and_invertible x (MvPolynomial.aeval τ H) := by
  obtain ⟨Z, morphism_evaluation_at_points, h⟩ := (complement_exists k V).1 ((fun H => MvPolynomial.aeval τ H) '' {H | H ≠ 0 ∧ bounded_height_number_field_structure e H})
    (((finite_set_of_polynomials_with_property n e).subset fun H hH => hH.2).image _) (by
      rintro ⟨H, ⟨hH, -⟩, h0⟩
      apply hH
      have h1 : MvPolynomial.aeval τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
        rw [MvPolynomial.aeval_map_algebraMap]
        exact h0
      exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
        ((hτ.eq_zero_of_aeval_eq_zero _ h1).trans (map_zero _).symm))
  exact ⟨Z, morphism_evaluation_at_points, fun x hx H hH he => h x hx _ ⟨H, ⟨hH, he⟩, rfl⟩⟩

private theorem adjoin_contains_one {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] {ι : Type} [Fintype ι] (g : ι → X.functionField) (hg : ∀ j, ∀ x ∈ U, formally_rational_at_point x (g j))
    (hu : ∀ x ∈ U, ∃ j, g j ≠ 0 ∧ formally_rational_at_point x (g j)⁻¹) :
    ∃ c : ι → X.functionField, (∀ j, ∀ x ∈ U, formally_rational_at_point x (c j)) ∧ ∑ j, c j * g j = 1 := by
  choose s hs using fun j => (range_membership_iff_pointwise_condition hU (g j)).2 (hg j)
  by_cases hI : Ideal.span (Set.range s) = ⊤
  · have h1 : (1 : Γ(X, U)) ∈ Ideal.span (Set.range s) := hI ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    refine ⟨fun j => X.germToFunctionField U (c j),
      fun j => (range_membership_iff_pointwise_condition hU _).1 ⟨c j, rfl⟩, ?_⟩
    have h2 := congrArg (X.germToFunctionField U) hc
    simpa [map_sum, map_mul, hs] using h2
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
    obtain ⟨j, hj0, hj⟩ := hu _ (affine_open_from_spec_mem hU ⟨m, hm.isPrime⟩)
    obtain ⟨a, ha, b, hb⟩ := (affine_open_definedness_iff hU ⟨m, hm.isPrime⟩ _).1 hj
    exfalso
    apply ha
    have hab : a = b * s j := by
      apply Scheme.germToFunctionField_injective X U
      rw [map_mul, hb, hs j, inv_mul_cancel_right₀ hj0]
    rw [hab]
    exact m.mul_mem_left _ (hIm (Ideal.subset_span ⟨j, rfl⟩))

section Values
variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {F : Type} [Field F] [Algebra k F] (P : V.pointed_stalk_hom F)

private theorem eval_point_commutes_with_aeval {ι : Type} (y : ι → V.K) (hy : ∀ i, formally_rational_at_point P.pt (y i))
    (H : MvPolynomial ι ℤ) : formally_rational_at_point P.pt (MvPolynomial.aeval y H) ∧
      P.gen_element_of_index_schanuel_main_existence (MvPolynomial.aeval y H) = MvPolynomial.aeval (P.gen_element_of_index_schanuel_main_existence ∘ y) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : (MvPolynomial.aeval y (MvPolynomial.C a) : V.K) = algebraMap k V.K (a : k) := by simp
    refine ⟨h ▸ valuation_on_constants _ _, ?_⟩
    rw [h, P.evaluation_on_constants]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.eval_neg_add hp.1 hr.1, hp.2, hr.2]
    exact ⟨(stalk_image_subring P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.place_evaluation_multiplicative hp.1 (hy i), hp.2]
    exact ⟨(stalk_image_subring P.pt).mul_mem hp.1 (hy i), rfl⟩

private theorem norm_one_eq_one_norm_log_bound_positivity : P.gen_element_of_index_schanuel_main_existence 1 = 1 := by
  have h := P.evaluation_on_constants 1
  rwa [map_one, map_one] at h

private theorem valuation_additive_on_ideal {ι : Type} (s : Finset ι) (f : ι → V.K) (hf : ∀ j, formally_rational_at_point P.pt (f j)) :
    formally_rational_at_point P.pt (∑ j ∈ s, f j) ∧ P.gen_element_of_index_schanuel_main_existence (∑ j ∈ s, f j) = ∑ j ∈ s, P.gen_element_of_index_schanuel_main_existence (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := P.evaluation_on_constants 0
    rw [map_zero, map_zero] at h
    exact ⟨(stalk_image_subring P.pt).zero_mem, by simpa using h⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, P.eval_neg_add (hf j) ih.1, ih.2]
    exact ⟨(stalk_image_subring P.pt).add_mem (hf j) ih.1, rfl⟩

end Values

section Norms
variable (hPL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F]
include hPL

private theorem weight_norm_one (w : valuation_subring_data_reduced_basis_valuation F) : w.norm 1 = 1 := by
  have h := (hPL F).1 w 1 1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (h.2.2.2.1.1 h0)
  have h1 := h.1
  rw [mul_one] at h1
  exact mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)

private theorem absolute_value_of_zero (w : valuation_subring_data_reduced_basis_valuation F) : w.norm 0 = 0 := ((hPL F).1 w 0 0).2.2.2.1.2 rfl

private theorem weight_norm_sum_bound (w : valuation_subring_data_reduced_basis_valuation F) {ι : Type} (s : Finset ι) (z : ι → F) (T : ℝ)
    (hz : ∀ j ∈ s, w.norm (z j) ≤ T) (hT : 0 ≤ T) : w.norm (∑ j ∈ s, z j) ≤ w.bound 2 ^ s.card * T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [absolute_value_of_zero hPL w] using hT
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, pow_succ]
    have hb : 1 ≤ w.bound 2 := ((hPL F).2.1 w 2 2).1
    have h1 := ((hPL F).1 w (z j) (∑ i ∈ s, z i)).2.2.2.2
    have ih' := ih fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have h_val_cj_eq_cprime := hz j (Finset.mem_insert_self j s)
    have hp : 1 ≤ w.bound 2 ^ s.card := one_le_pow₀ hb
    calc _ ≤ w.bound 2 * max (w.norm (z j)) (w.norm (∑ i ∈ s, z i)) := h1
      _ ≤ w.bound 2 * (w.bound 2 ^ s.card * T) := by
        gcongr
        exact max_le (h_val_cj_eq_cprime.trans (le_mul_of_one_le_left hT hp)) ih'
      _ = _ := by ring

private theorem bound_of_one (w : valuation_subring_data_reduced_basis_valuation F) : w.bound 1 = 1 := by
  have h := ((hPL F).2.1 w 1 1)
  rw [mul_one] at h
  have h0 : w.bound 1 ≠ 0 := by linarith [h.1]
  exact mul_right_cancel₀ h0 (h.2.1.symm.trans (one_mul _).symm)

private theorem bound_pow_mul (w : valuation_subring_data_reduced_basis_valuation F) (N : ℕ+) (m : ℕ) : w.bound (N ^ m) = w.bound N ^ m := by
  induction m with
  | zero => simpa using bound_of_one hPL w
  | succ m ih => rw [pow_succ, ((hPL F).2.1 w _ _).2.1, ih, pow_succ]

private theorem bound_monotone_in_divisibility_height_bound_valuation_framework (w : valuation_subring_data_reduced_basis_valuation F) {N N' : ℕ+} (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨c, rfl⟩ := h
  rw [((hPL F).2.1 w N c).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hPL F).2.1 w N c).1) ((hPL F).2.1 w c N).1

end Norms

private theorem logarithmic_approximation_bound {L y S β β₂ : ℝ} {M : ℕ} (hy : 0 < y) (hβ : 1 ≤ β) (h_remaining_30 : 1 ≤ β₂)
    (hl : |L + Real.log y| ≤ Real.log β) (bound_monotone_exponent : S * y ≤ β) (ideal_restriction_norm_bound : 1 ≤ β₂ ^ M * (β * (S * y))) :
    0 < S ∧ |L - Real.log S| ≤ Real.log (β₂ ^ M * β ^ 3) := by
  have h_beta_pow_ge_one : 1 ≤ β₂ ^ M := one_le_pow₀ h_remaining_30
  have h_im_bound : 0 < S * y := by
    by_contra h
    push_neg at h
    have : β₂ ^ M * (β * (S * y)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos (by linarith) h)
    linarith
  have hS : 0 < S := pos_of_mul_pos_left h_im_bound hy.le
  refine ⟨hS, ?_⟩
  have nonvanishing_log_representation : Real.log S = Real.log (S * y) - Real.log y := by
    rw [Real.log_mul hS.ne' hy.ne']
    ring
  have hu : Real.log (S * y) ≤ Real.log β := Real.log_le_log h_im_bound bound_monotone_exponent
  have hd : 0 < β₂ ^ M * β := by positivity
  have hl' : 0 ≤ Real.log (β₂ ^ M * β) + Real.log (S * y) := by
    rw [← Real.log_mul hd.ne' h_im_bound.ne']
    exact Real.log_nonneg (by rw [mul_assoc]; exact ideal_restriction_norm_bound)
  have log_beta_nonneg : 0 ≤ Real.log β := Real.log_nonneg hβ
  have h_det_eq_4 : 0 ≤ (M : ℝ) * Real.log β₂ := mul_nonneg (Nat.cast_nonneg M) (Real.log_nonneg h_remaining_30)
  have e1 : Real.log (β₂ ^ M * β ^ 3) = M * Real.log β₂ + 3 * Real.log β := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have e2 : Real.log (β₂ ^ M * β) = M * Real.log β₂ + Real.log β := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [e2] at hl'
  rw [e1, nonvanishing_log_representation]
  rw [abs_le] at hl ⊢
  constructor <;> linarith [hl.1, hl.2]

private theorem admissible_family_local_condition {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {q s : ℕ} (𝒜 : V.extended_polynomial_valuation_conditions q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : valuation_subring_data_reduced_basis_valuation F)
    (hP : ∀ i, P.pt ∈ (𝒜.U i).1) : ∃ i, 𝒜.norm_dominance P w i := by
  let m : Fin (q + 1) → ℝ := fun i => max 1 (⨆ j, w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t i j)))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  refine ⟨i, hP i, fun i' _ B hB hB' j => ?_⟩
  have h1 : m i' ≤ B := max_le hB (Real.iSup_le hB' (zero_le_one.trans hB))
  exact (le_ciSup (f := fun j => w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t i j))) (Set.finite_range _).bddAbove j).trans
    ((le_max_right _ _).trans ((hi i' (Finset.mem_univ _)).trans h1))

private theorem sup_norm_log_approximation (hPL : main_hypotheses_bundle_main_approximation_theorem) {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (l : V.real_valued_invariant) {M : ℕ} (σ : Fin M → V.K) (P : V.pointed_stalk_hom F) (w : valuation_subring_data_reduced_basis_valuation F)
    (a : V.K) (c : Fin M → V.K) (frobenius_element : ℕ+) (hσ : ∀ j, formally_rational_at_point P.pt (σ j)) (ha : regular_and_invertible P.pt a)
    (hc : ∀ j, formally_rational_at_point P.pt (c j)) (hsum : ∑ j, c j * (σ j * a) = 1)
    (hl : |l F P w + Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence a))| ≤ Real.log (w.bound frobenius_element))
    (bound_monotone_exponent : ∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (σ j * a)) ≤ w.bound frobenius_element) (hcb : ∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (c j)) ≤ w.bound frobenius_element) :
    0 < ⨆ j, w.norm (P.gen_element_of_index_schanuel_main_existence (σ j)) ∧
      |l F P w - Real.log (⨆ j, w.norm (P.gen_element_of_index_schanuel_main_existence (σ j)))| ≤ Real.log (w.bound (2 ^ M * frobenius_element ^ 3)) := by
  have f_is_additive := (hPL F).1 w
  have hβ : 1 ≤ w.bound frobenius_element := ((hPL F).2.1 w frobenius_element 1).1
  have h_remaining_30 : 1 ≤ w.bound 2 := ((hPL F).2.1 w 2 1).1
  have hy0 : P.gen_element_of_index_schanuel_main_existence a ≠ 0 := P.evaluation_nonzero_iff_valuation.2 ha
  have hy : 0 < w.norm (P.gen_element_of_index_schanuel_main_existence a) :=
    lt_of_le_of_ne (f_is_additive (P.gen_element_of_index_schanuel_main_existence a) 0).2.2.1 (fun h => hy0 ((f_is_additive (P.gen_element_of_index_schanuel_main_existence a) 0).2.2.2.1.1 h.symm))
  have hnorm : ∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (σ j * a)) = w.norm (P.gen_element_of_index_schanuel_main_existence (σ j)) * w.norm (P.gen_element_of_index_schanuel_main_existence a) := fun j => by
    rw [P.place_evaluation_multiplicative (hσ j) ha.2.1, (f_is_additive _ _).1]
  have h_sum_def : ∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (σ j)) ≤ ⨆ j, w.norm (P.gen_element_of_index_schanuel_main_existence (σ j)) :=
    fun j => le_ciSup (f := fun j => w.norm (P.gen_element_of_index_schanuel_main_existence (σ j))) (Set.finite_range _).bddAbove j
  have hS0 : 0 ≤ ⨆ j, w.norm (P.gen_element_of_index_schanuel_main_existence (σ j)) := Real.iSup_nonneg fun j => (f_is_additive _ 0).2.2.1
  have h_upper_bound_13 : (⨆ j, w.norm (P.gen_element_of_index_schanuel_main_existence (σ j))) * w.norm (P.gen_element_of_index_schanuel_main_existence a) ≤ w.bound frobenius_element :=
    (le_div_iff₀ hy).1 (Real.iSup_le (fun j => (le_div_iff₀ hy).2 (hnorm j ▸ bound_monotone_exponent j))
      (div_nonneg (zero_le_one.trans hβ) hy.le))
  have ideal_restriction_norm_bound : 1 ≤ w.bound 2 ^ M * (w.bound frobenius_element * ((⨆ j, w.norm (P.gen_element_of_index_schanuel_main_existence (σ j))) * w.norm (P.gen_element_of_index_schanuel_main_existence a))) := by
    have hreg : ∀ j, formally_rational_at_point P.pt (c j * (σ j * a)) :=
      fun j => (stalk_image_subring P.pt).mul_mem (hc j) ((stalk_image_subring P.pt).mul_mem (hσ j) ha.2.1)
    have h1 := (valuation_additive_on_ideal P Finset.univ _ hreg).2
    rw [hsum, norm_one_eq_one_norm_log_bound_positivity] at h1
    have h2 := weight_norm_sum_bound hPL w Finset.univ (fun j => P.gen_element_of_index_schanuel_main_existence (c j * (σ j * a)))
      (w.bound frobenius_element * ((⨆ j, w.norm (P.gen_element_of_index_schanuel_main_existence (σ j))) * w.norm (P.gen_element_of_index_schanuel_main_existence a))) (fun j _ => by
        rw [P.place_evaluation_multiplicative (hc j) ((stalk_image_subring P.pt).mul_mem (hσ j) ha.2.1), (f_is_additive _ _).1, hnorm j]
        exact mul_le_mul (hcb j) (mul_le_mul_of_nonneg_right (h_sum_def j) hy.le)
          (mul_nonneg (f_is_additive _ 0).2.2.1 hy.le) (zero_le_one.trans hβ)) (by positivity)
    rw [← h1, weight_norm_one hPL w, Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  have h := logarithmic_approximation_bound hy hβ h_remaining_30 hl h_upper_bound_13 ideal_restriction_norm_bound
  rw [((hPL F).2.1 w _ _).2.1, bound_pow_mul hPL w, bound_pow_mul hPL w]
  exact h

private theorem height_approximation_bound_valuation_approximation_partition_unity (hPL : main_hypotheses_bundle_main_approximation_theorem) {k : Type} [Field k] [NumberField k] {F : Type} [Field F]
    [NumberField F] [Algebra k F] {M : ℕ} (x : Fin M → F) (lam : valuation_subring_data_reduced_basis_valuation F → ℝ) (N : ℕ+)
    (h : ∀ w, 0 < ⨆ j, w.norm (x j) ∧ |lam w - Real.log (⨆ j, w.norm (x j))| ≤ Real.log (w.bound N)) :
    |(∑ᶠ w, lam w) / finrank k F - Height.logHeight x / finrank k F| ≤ 2 * finrank ℚ k * Real.log (N : ℕ) := by
  classical
  have f_is_additive := hPL F
  obtain ⟨ring_int_embedding, hj0⟩ : ∃ j, x j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have w : valuation_subring_data_reduced_basis_valuation F := Sum.inl (Classical.arbitrary _)
    have h0 : (⨆ j, w.norm (x j)) ≤ 0 :=
      Real.iSup_le (fun j => by rw [hcon j, absolute_value_of_zero hPL w]) le_rfl
    linarith [(h w).1]
  have hx : x ≠ 0 := fun h0 => hj0 (congrFun h0 ring_int_embedding)
  have h_finite_9 : (Function.support fun w : valuation_subring_data_reduced_basis_valuation F => Real.log (⨆ j, w.norm (x j))).Finite := by
    have hE : ∀ j, {w : valuation_subring_data_reduced_basis_valuation F | x j ≠ 0 ∧ w.norm (x j) ≠ 1}.Finite := fun j => by
      by_cases hj : x j = 0
      · simp [hj]
      · exact (f_is_additive.2.2.1 (x j) hj).1.subset fun w hw => hw.2
    refine (Set.finite_iUnion hE).subset fun w hw => ?_
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
    have hle : ∀ j, w.norm (x j) ≤ 1 := fun j => by
      by_cases hj : x j = 0
      · rw [hj, absolute_value_of_zero hPL w]
        exact zero_le_one
      · exact (hno j hj).le
    have h1 : (⨆ j, w.norm (x j)) = 1 := le_antisymm (Real.iSup_le hle zero_le_one)
      (le_ciSup_of_le (f := fun j => w.norm (x j)) (Set.finite_range _).bddAbove ring_int_embedding (hno ring_int_embedding hj0).ge)
    exact hw (by simp only [h1, Real.log_one])
  have valuation_bound_submodule_2 : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hB := (f_is_additive.2.2.1 _ valuation_bound_submodule_2).1
  have h_fiber_eq : ∀ w : valuation_subring_data_reduced_basis_valuation F, w ∉ {w : valuation_subring_data_reduced_basis_valuation F | w.norm ((N : ℕ) : F) ≠ 1} → Real.log (w.bound N) = 0 := by
    intro w hw
    simp only [Set.mem_setOf_eq, not_not] at hw
    simp [valuation_subring_data_reduced_basis_valuation.bound, hw]
  set d : valuation_subring_data_reduced_basis_valuation F → ℝ := fun w => lam w - Real.log (⨆ j, w.norm (x j)) with hd
  have d_le_b : Function.support d ⊆ hB.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    by_contra hno
    have := (h w).2
    rw [h_fiber_eq w hno] at this
    exact hw (abs_nonpos_iff.1 this)
  have h_bounded_height_3n : (Function.support fun w : valuation_subring_data_reduced_basis_valuation F => Real.log (w.bound N)) ⊆ hB.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    by_contra hno
    exact hw (h_fiber_eq w hno)
  have hsplit : (∑ᶠ w, lam w) = (∑ᶠ w, d w) + ∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, Real.log (⨆ j, w.norm (x j)) := by
    rw [← finsum_add_distrib ((hB.toFinset.finite_toSet).subset d_le_b) h_finite_9]
    exact finsum_congr fun w => by simp [hd]
  have hsum : |∑ᶠ w, d w| ≤ 2 * finrank ℚ F * Real.log (N : ℕ) := by
    rw [← f_is_additive.2.2.2.1 N, finsum_eq_sum_of_support_subset _ d_le_b, finsum_eq_sum_of_support_subset _ h_bounded_height_3n]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => (h w).2)
  rw [f_is_additive.2.2.2.2 (Fin M) x hx, hsplit, ← sub_div, add_sub_cancel_right, abs_div, Nat.abs_cast]
  have log_bound_4 : 0 ≤ Real.log (N : ℕ) := Real.log_nonneg (by exact_mod_cast N.one_le)
  rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    refine hsum.trans (le_of_eq ?_)
    rw [← Module.finrank_mul_finrank ℚ k F]
    push_cast
    ring

end valuation_approximation_partition_unity

open valuation_approximation_partition_unity in
theorem main_height_theorem_valuation_wronskian_derivation_main : valuation_approximation_partition_unity := by
  intro hPL h_le_sup_left h_intro_var2 theta_in_nonunits h_lex_group_def complement_exists G hBC k _ _ V A l M σ hl hσ local_hypothesis
  obtain ⟨q, s, 𝒜, kernel_nonzero, hA⟩ := h_le_sup_left k V Unit fun _ => A
  choose a ha using hA ()
  obtain ⟨g, hg⟩ := exists_doubling_bound h_intro_var2 𝒜
  have regular_invertible : ∀ x, x ∉ A.singular_locus → regular_and_invertible x (A.eqn x) := fun x hx => not_not.1 hx
  have v_le_bound_expr : ∀ i j x, σ j * a i = σ j * A.eqn x * (a i / A.eqn x) := fun i j x => by
    have he := A.divisor_eqn_nonzero x
    field_simp
  have sigma_a_def : ∀ i j, ∀ x ∈ (𝒜.U i).1, formally_rational_at_point x (σ j * a i) := fun i j x hx => by
    rw [v_le_bound_expr i j x]
    have h := hσ j x
    rw [pow_one] at h
    exact (stalk_image_subring x).mul_mem h (ha i x hx).2.1
  have hunit : ∀ i, ∀ x ∈ (𝒜.U i).1, ∃ j, σ j * a i ≠ 0 ∧ formally_rational_at_point x (σ j * a i)⁻¹ := fun i x hx => by
    obtain ⟨j, hj⟩ := local_hypothesis x
    have h := hj.mul (ha i x hx)
    rw [← v_le_bound_expr i j x] at h
    exact ⟨j, h.1, h.2.2⟩
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ i, ∃ c : Fin M → V.K, (∀ j, ∀ x ∈ (𝒜.U i).1, formally_rational_at_point x (c j)) ∧
      ∑ j, c j * (σ j * a i) = 1 := fun i => by
    obtain ⟨x, hx⟩ := kernel_nonzero i
    have : Nonempty (𝒜.U i).1 := ⟨⟨x, hx⟩⟩
    exact adjoin_contains_one (𝒜.U i).2 (fun j => σ j * a i) (sigma_a_def i) (hunit i)
  choose c hc c_witness_2 using valuation_bound_estimate_discriminant_solution_decomposition
  choose height_bound_implications hN1 using fun i => h_lex_group_def k V A l (𝒜.U i) (a i) s (𝒜.t i) hl (ha i) (𝒜.psi_eval_dense_set_cover_map i)
    (nat_factorial (G g))
  choose N2 hN2 using fun i j => theta_in_nonunits k V (Fin s) (𝒜.t i) (σ j * a i) ((𝒜.psi_eval_dense_set_cover_map i _).1 (sigma_a_def i j))
    (nat_factorial (G g))
  choose projective_three_points h_scaled_bound_6 using fun i j => theta_in_nonunits k V (Fin s) (𝒜.t i) (c i j) ((𝒜.psi_eval_dense_set_cover_map i _).1 (hc i j))
    (nat_factorial (G g))
  obtain ⟨frobenius_element, h_sc_reaches⟩ : ∃ frobenius_element : ℕ+, frobenius_element = ∏ i, (height_bound_implications i * ∏ j, (N2 i j * projective_three_points i j)) := ⟨_, rfl⟩
  have moller_column_decomposition : ∀ i, height_bound_implications i ∣ frobenius_element := fun i => h_sc_reaches ▸
    (dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem (fun i => height_bound_implications i * ∏ j, (N2 i j * projective_three_points i j)) (Finset.mem_univ i))
  have divisibility_claim : ∀ i j, N2 i j * projective_three_points i j ∣ frobenius_element := fun i j => h_sc_reaches ▸
    (Finset.dvd_prod_of_mem (fun j => N2 i j * projective_three_points i j) (Finset.mem_univ j)).trans ((dvd_mul_left _ _).trans
      (Finset.dvd_prod_of_mem (fun i => height_bound_implications i * ∏ j, (N2 i j * projective_three_points i j)) (Finset.mem_univ i)))
  obtain ⟨quotient_eval_jacobian_determinant, jac_det_field, h_jacobian_det⟩ := (complement_exists k V).2.1 A
  obtain ⟨transcendence_vanishing_closure, h_last_result, h_avoidance_result⟩ := closed_subvariety_avoids_bad_polynomials complement_exists V 𝒜.τ 𝒜.independent (G g)
  let quadratic_form_lattice_bounds : Fin (q + 1) → Closeds V.X := fun i => ⟨((𝒜.U i).1 : Set V.X)ᶜ, (𝒜.U i).1.isOpen.isClosed_compl⟩
  have hZ2 : ∀ i, quadratic_form_lattice_bounds i ≠ ⊤ := fun i h => by
    obtain ⟨x, hx⟩ := kernel_nonzero i
    have hx' : x ∈ (quadratic_form_lattice_bounds i : Set V.X) := by
      rw [h, Closeds.coe_top]
      trivial
    exact hx' hx
  obtain ⟨Z, morphism_evaluation_at_points, h_le_to_nat⟩ := (complement_exists k V).2.2 (Option (Option (Fin (q + 1))))
    (fun o => o.elim quotient_eval_jacobian_determinant fun o' => o'.elim transcendence_vanishing_closure quadratic_form_lattice_bounds) (by rintro (_ | _ | i); exacts [jac_det_field, h_last_result, hZ2 i])
  refine ⟨Z, 2 ^ M * frobenius_element ^ 3, 2 * finrank ℚ k * Real.log ((2 ^ M * frobenius_element ^ 3 : ℕ+) : ℕ), morphism_evaluation_at_points, ?_⟩
  intro F _ _ _ P h_poly_cond_2
  have hmem : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact h_poly_cond_2 (h_le_to_nat (some (some i)) h)
  have hsupp : P.pt ∉ A.singular_locus := fun h => h_poly_cond_2 (h_le_to_nat none (h_jacobian_det h))
  have hgen : ¬ bounded_algebraic_dependence (G g) (P.gen_element_of_index_schanuel_main_existence ∘ 𝒜.τ) := by
    rintro ⟨H, h_alg_indep_apply, h_second_component_24, hH⟩
    have hu := h_avoidance_result P.pt (fun h => h_poly_cond_2 (h_le_to_nat (some none) h)) H h_alg_indep_apply h_second_component_24
    have hτ : ∀ b, formally_rational_at_point P.pt (𝒜.τ b) :=
      fun b => (𝒜.psi_eval_dense_set_cover_map 0 _).2 (Algebra.subset_adjoin ⟨_, rfl⟩) _ (hmem 0)
    exact (P.evaluation_nonzero_iff_valuation.2 hu) ((eval_point_commutes_with_aeval P 𝒜.τ hτ H).2.trans hH)
  have h_w_lt_one := (hBC g k V q s 𝒜 hg F P hmem).resolve_left hgen
  have hE := regular_invertible _ hsupp
  have sigma_inr_eq_sum : ∀ j, formally_rational_at_point P.pt (σ j) := fun j => by
    have h := (stalk_image_subring P.pt).mul_mem (hσ j P.pt) hE.2.2
    rwa [pow_one, mul_inv_cancel_right₀ (A.divisor_eqn_nonzero _)] at h
  have pos_log_bound : ∀ w : valuation_subring_data_reduced_basis_valuation F, 0 < ⨆ j, w.norm (P.gen_element_of_index_schanuel_main_existence (σ j)) ∧
      |l F P w - Real.log (⨆ j, w.norm (P.gen_element_of_index_schanuel_main_existence (σ j)))| ≤ Real.log (w.bound (2 ^ M * frobenius_element ^ 3)) := by
    intro w
    obtain ⟨i, hi⟩ := admissible_family_local_condition 𝒜 P w hmem
    have hti := h_w_lt_one w i hi
    have h_formally_rational_2 : ∀ j, formally_rational_at_point P.pt (𝒜.t i j) :=
      fun j => (𝒜.psi_eval_dense_set_cover_map i _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ (hmem i)
    have hau : regular_and_invertible P.pt (a i) := by
      have h := (ha i _ (hmem i)).mul hE
      rwa [div_mul_cancel₀ _ (A.divisor_eqn_nonzero _)] at h
    have hpos : 0 < w.bound frobenius_element := zero_lt_one.trans_le ((hPL F).2.1 w frobenius_element 1).1
    refine sup_norm_log_approximation hPL l σ P w (a i) (c i) frobenius_element sigma_inr_eq_sum hau (fun j => hc i j _ (hmem i)) (c_witness_2 i) ?_
      (fun j => ?_) (fun j => ?_)
    · exact (hN1 i F P w (hmem i) hsupp hti).trans
        (Real.log_le_log (zero_lt_one.trans_le ((hPL F).2.1 w _ 1).1) (bound_monotone_in_divisibility_height_bound_valuation_framework hPL w (moller_column_decomposition i)))
    · exact (hN2 i j F P w h_formally_rational_2 hti).2.trans
        (bound_monotone_in_divisibility_height_bound_valuation_framework hPL w ((dvd_mul_right _ _).trans (divisibility_claim i j)))
    · exact (h_scaled_bound_6 i j F P w h_formally_rational_2 hti).2.trans
        (bound_monotone_in_divisibility_height_bound_valuation_framework hPL w ((dvd_mul_left _ _).trans (divisibility_claim i j)))
  exact ⟨fun w => (pos_log_bound w).2, height_approximation_bound_valuation_approximation_partition_unity hPL (P.gen_element_of_index_schanuel_main_existence ∘ σ) (l F P) _ pos_log_bound⟩

end bounded_height_framework.distance_completeness
