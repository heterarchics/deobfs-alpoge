module
public import Proofs.arithmetic_equidistribution_2
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.norm_log_bound_positivity
open AlgebraicGeometry NumberField TopologicalSpace bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.distance_completeness.proper_integral_group_object_etale_derivations_galois_spectrum

variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

private theorem unit_one_is_positive (x : V.X) : regular_and_invertible x (1 : V.K) :=
  ⟨one_ne_zero, ⟨1, map_one _⟩, by rw [inv_one]; exact ⟨1, map_one _⟩⟩

private theorem positive_pow_nat {x : V.X} {u : V.K} (hu : regular_and_invertible x u) : ∀ m : ℕ, regular_and_invertible x (u ^ m)
  | 0 => by rw [pow_zero]; exact unit_one_is_positive x
  | m + 1 => by rw [pow_succ]; exact (positive_pow_nat hu m).mul hu

private theorem positive_pow_int {x : V.X} {u : V.K} (hu : regular_and_invertible x u) : ∀ m : ℤ, regular_and_invertible x (u ^ m)
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast]; exact positive_pow_nat hu m
  | .negSucc m => by rw [zpow_negSucc]; exact (positive_pow_nat hu (m + 1)).mem_inv_x

private theorem positive_finset_prod {x : V.X} {ι : Type} (s : Finset ι) (u : ι → V.K)
    (hu : ∀ a ∈ s, regular_and_invertible x (u a)) :
    regular_and_invertible x (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact unit_one_is_positive x
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hu b (Finset.mem_insert_of_mem hb))

section Values
variable {F : Type} [Field F] [Algebra k F] (P : V.pointed_stalk_hom F)

private theorem norm_one_eq_one_norm_log_bound_positivity : P.gen_element_of_index_schanuel_main_existence 1 = 1 := by
  rw [← map_one (algebraMap k V.K), pointed_stalk_hom.evaluation_on_constants, map_one]

private theorem norm_pow_nat {u : V.K} (hu : regular_and_invertible P.pt u) :
    ∀ m : ℕ, P.gen_element_of_index_schanuel_main_existence (u ^ m) = P.gen_element_of_index_schanuel_main_existence u ^ m
  | 0 => by rw [pow_zero, pow_zero, norm_one_eq_one_norm_log_bound_positivity]
  | m + 1 => by
    rw [pow_succ, pow_succ, P.evaluation_multiplicative_quadratic_form_evaluation_properties (positive_pow_nat hu m).2.1 hu.2.1, norm_pow_nat hu m]

private theorem norm_pow_int {u : V.K} (hu : regular_and_invertible P.pt u) :
    ∀ m : ℤ, P.gen_element_of_index_schanuel_main_existence (u ^ m) = P.gen_element_of_index_schanuel_main_existence u ^ m
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, norm_pow_nat P hu]
  | .negSucc m => by
    rw [zpow_negSucc, zpow_negSucc, P.evaluation_inv (positive_pow_nat hu (m + 1)), norm_pow_nat P hu]

private theorem norm_finset_prod_norm_log_bound_positivity {ι : Type} (s : Finset ι) (u : ι → V.K)
    (hu : ∀ a ∈ s, regular_and_invertible P.pt (u a)) :
    P.gen_element_of_index_schanuel_main_existence (∏ a ∈ s, u a) = ∏ a ∈ s, P.gen_element_of_index_schanuel_main_existence (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, norm_one_eq_one_norm_log_bound_positivity]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, regular_and_invertible P.pt (u b) := fun b hb => hu b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.evaluation_multiplicative_quadratic_form_evaluation_properties (hu a (Finset.mem_insert_self a s)).2.1 (positive_finset_prod s u hs).2.1, ih hs]

private theorem eval_point_commutes_with_aeval {σ : Type} (τ : σ → V.K) (hτ : ∀ j, formally_rational_at_point P.pt (τ j))
    (H : MvPolynomial σ ℤ) :
    formally_rational_at_point P.pt (MvPolynomial.aeval τ H) ∧
      P.gen_element_of_index_schanuel_main_existence (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.gen_element_of_index_schanuel_main_existence ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C m =>
    have hm : MvPolynomial.aeval τ (MvPolynomial.C m) = algebraMap k V.K (m : k) := by simp
    rw [hm]
    refine ⟨valuation_on_constants _ _, ?_⟩
    rw [pointed_stalk_hom.evaluation_on_constants]
    simp
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨(stalk_image_subring P.pt).add_mem hp.1 hq.1, by rw [P.derivation_map_add hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨(stalk_image_subring P.pt).mul_mem hp.1 (hτ j), by rw [P.evaluation_multiplicative_quadratic_form_evaluation_properties hp.1 (hτ j), hp.2]; rfl⟩

end Values

section Norms
variable (hL : product_formula_axiom) {F : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F)
include hL

private theorem norm_pos_of_ne_zero_norm_log_bound_positivity {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (fun h => hx (((hL F).1 w x x).2.2.2.1.1 h.symm))

private theorem log_norm_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w.norm (x * y)) = Real.log (w.norm x) + Real.log (w.norm y) := by
  rw [((hL F).1 w x y).1, Real.log_mul (norm_pos_of_ne_zero_norm_log_bound_positivity hL w hx).ne' (norm_pos_of_ne_zero_norm_log_bound_positivity hL w hy).ne']

private theorem log_norm_one : Real.log (w.norm 1) = 0 := by
  have h := log_norm_mul hL w (one_ne_zero (α := F)) one_ne_zero
  rw [mul_one] at h
  linarith

private theorem log_norm_pow_nat {x : F} (hx : x ≠ 0) :
    ∀ m : ℕ, Real.log (w.norm (x ^ m)) = m * Real.log (w.norm x)
  | 0 => by rw [pow_zero, log_norm_one hL w]; simp
  | m + 1 => by
    rw [pow_succ, log_norm_mul hL w (pow_ne_zero m hx) hx, log_norm_pow_nat hx m]
    push_cast
    ring

private theorem log_norm_zpow_int {x : F} (hx : x ≠ 0) :
    ∀ m : ℤ, Real.log (w.norm (x ^ m)) = m * Real.log (w.norm x)
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast, log_norm_pow_nat hL w hx]; simp
  | .negSucc m => by
    rw [zpow_negSucc, ((hL F).1 w (x ^ (m + 1)) 1).2.1, Real.log_inv, log_norm_pow_nat hL w hx,
      Int.cast_negSucc]
    push_cast
    ring

private theorem log_norm_finset_prod {ι : Type} (s : Finset ι) (x : ι → F) (hx : ∀ a ∈ s, x a ≠ 0) :
    Real.log (w.norm (∏ a ∈ s, x a)) = ∑ a ∈ s, Real.log (w.norm (x a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, log_norm_one hL w]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, x b ≠ 0 := fun b hb => hx b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      log_norm_mul hL w (hx a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 hs), ih hs]

private theorem log_bound_nonneg_norm_log_bound_positivity (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg ((hL F).2.1 w N 1).1

private theorem log_bound_mul_norm_log_bound_positivity (N N' : ℕ+) :
    Real.log (w.bound (N * N')) = Real.log (w.bound N) + Real.log (w.bound N') := by
  have h1 := ((hL F).2.1 w N N').1
  have h2 := ((hL F).2.1 w N' N).1
  rw [((hL F).2.1 w N N').2.1, Real.log_mul (by linarith) (by linarith)]

private theorem log_bound_one : Real.log (w.bound 1) = 0 := by
  have h := log_bound_mul_norm_log_bound_positivity hL w 1 1
  rw [mul_one] at h
  linarith

private theorem log_bound_pow_nat (N : ℕ+) :
    ∀ m : ℕ, Real.log (w.bound (N ^ m)) = m * Real.log (w.bound N)
  | 0 => by rw [pow_zero, log_bound_one hL w]; simp
  | m + 1 => by
    rw [pow_succ, log_bound_mul_norm_log_bound_positivity hL w, log_bound_pow_nat N m]
    push_cast
    ring

private theorem log_bound_finset_prod {ι : Type} (s : Finset ι) (N : ι → ℕ+) :
    Real.log (w.bound (∏ a ∈ s, N a)) = ∑ a ∈ s, Real.log (w.bound (N a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, log_bound_one hL w]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, log_bound_mul_norm_log_bound_positivity hL w, ih]

end Norms

private theorem finite_set_of_polynomials_with_property (e : ℕ) (σ : Type) [Finite σ] :
    {H : MvPolynomial σ ℤ | bounded_height_number_field_structure e H}.Finite := by
  classical
  let φ : MvPolynomial σ ℤ → (σ → Fin (e + 1)) → ℤ := fun H m =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  have hsupp : ∀ H : MvPolynomial σ ℤ, bounded_height_number_field_structure e H → ∀ m ∈ H.support, ∀ i, m i ≤ e :=
    fun H hH m hm i => (MvPolynomial.monomial_le_degreeOf i hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)
  have hcoeff : ∀ H : MvPolynomial σ ℤ, bounded_height_number_field_structure e H → ∀ m, (H.coeff m).natAbs ≤ 2 ^ e := by
    intro H hH m
    by_cases hm : m ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        hm).trans hH.2
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      simp
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨H, hH, rfl⟩ m _
    have h1 := hcoeff H hH (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have h2 : |φ H m| ≤ 2 ^ e := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h1
    exact abs_le.1 h2
  · intro H hH H' h_apply_4 h
    ext m
    by_cases hm : ∀ i, m i ≤ e
    · have := congrFun h (fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simpa [φ] using this
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      rw [MvPolynomial.notMem_support_iff.1 (fun h' => absurd (hsupp H hH m h' i) (not_le.2 hi)),
        MvPolynomial.notMem_support_iff.1 (fun h' => absurd (hsupp H' h_apply_4 m h' i) (not_le.2 hi))]

private theorem aeval_nonzero_transfer [NumberField k] {n : ℕ} {τ : Fin n → V.K}
    (hτ : AlgebraicIndependent ℚ τ)
    {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : MvPolynomial.aeval τ H ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hH
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := hτ (h.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem exists_cover_index [NumberField k] {q s : ℕ} (𝒜 : V.covering_data_divisor_valuation_covering_data q s) {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (hP : ∀ i, P.pt ∈ (𝒜.U i).1) (w : theory_with_continuous_lub F) :
    ∃ i, 𝒜.norm_dominance P w i := by
  let M : Fin (q + 1) → ℝ := fun i => Finset.univ.fold max 1 fun j => w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t i j))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ M Finset.univ_nonempty
  refine ⟨i, hP i, fun i' _ B hB homogeneous_poly_eval_bound_galois_valuation_analytic_structure j => ?_⟩
  have h1 : M i' ≤ B := (Finset.fold_max_le B).2 ⟨hB, fun j _ => homogeneous_poly_eval_bound_galois_valuation_analytic_structure j⟩
  exact ((Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)).trans
    ((hi i' (Finset.mem_univ _)).trans h1)

private theorem evaluation_divisibility_monotone {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem regular_function_local_product {ι : Type} [Fintype ι] (D : ι → V.divisor_data) (n : ι → ℤ)
    (f : V.K) (hreg : ∀ x, formally_rational_at_point x (f * ∏ a, (D a).eqn x ^ n a)) (U : V.X.affineOpens)
    (h : ι → V.K)
    (hh : ∀ a, (D a).ratio_regular_on_affine U (h a)) : ∀ x ∈ U.1, formally_rational_at_point x (f * ∏ a, h a ^ n a) := by
  intro x hx
  have hsplit : f * ∏ a, h a ^ n a =
      (f * ∏ a, (D a).eqn x ^ n a) * ∏ a, (h a / (D a).eqn x) ^ n a := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← mul_zpow]
    congr 1
    field_simp [(D a).divisor_eqn_nonzero x]
  rw [hsplit]
  exact (stalk_image_subring x).mul_mem (hreg x)
    (positive_finset_prod _ _ fun a _ => positive_pow_int (hh a x hx) (n a)).2.1

private theorem tower_existence_from_integer [NumberField k] (hU : proper_closed_generic_point_regularity) {q s : ℕ} (𝒜 : V.covering_data_divisor_valuation_covering_data q s)
    (kernel_nonzero : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (e : ℕ) {ι : Type} [Finite ι] (D : ι → V.divisor_data) (f : V.K)
    (hf : f ≠ 0) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, (∀ i, x ∈ (𝒜.U i).1) ∧ regular_and_invertible x f ∧
      (∀ a, x ∉ (D a).singular_locus) ∧ ∀ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 → bounded_height_number_field_structure e H →
        regular_and_invertible x (MvPolynomial.aeval 𝒜.τ H) := by
  obtain ⟨h1, h2, h3⟩ := hU k V
  let Φ : Set V.K := insert f ((fun H => MvPolynomial.aeval 𝒜.τ H) '' {H | H ≠ 0 ∧ bounded_height_number_field_structure e H})
  have hΦ : Φ.Finite := (((finite_set_of_polynomials_with_property e (Fin V.dim)).subset fun H hH => hH.2).image _).insert f
  have h0 : (0 : V.K) ∉ Φ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hf h.symm
    · exact aeval_nonzero_transfer 𝒜.independent hH.1 h
  obtain ⟨Z₁, finite_reindex_prop, zero_set_containment⟩ := h1 Φ hΦ h0
  choose Z₂ h_decay h_z2_prop using fun a => h2 (D a)
  let Z₃ : Closeds V.X := ⟨(⋂ i, ((𝒜.U i).1 : Set V.X))ᶜ,
    (isOpen_iInter_of_finite fun i => (𝒜.U i).1.isOpen).isClosed_compl⟩
  have h_z3_ne_top : Z₃ ≠ ⊤ := by
    intro h
    have hg : genericPoint V.X ∈ Z₃ := by rw [h]; exact trivial
    exact hg (Set.mem_iInter.2 fun i => generic_point_in_nonempty_open (kernel_nonzero i).choose_spec)
  obtain ⟨Z, morphism_evaluation_at_points, hle⟩ := h3 (Option (Option ι)) (fun o => o.elim Z₁ fun o' => o'.elim Z₃ Z₂) (by
    rintro (_ | _ | a)
    exacts [finite_reindex_prop, h_z3_ne_top, h_decay a])
  refine ⟨Z, morphism_evaluation_at_points, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · have three_x_le_j : x ∉ Z₃ := fun h => hx (hle (some none) h)
    exact Set.mem_iInter.1 (not_not.1 three_x_le_j)
  · exact zero_set_containment x (fun h => hx (hle none h)) f (Set.mem_insert f _)
  · exact fun a h => hx (hle (some (some a)) (h_z2_prop a h))
  · exact fun H hH hb => zero_set_containment x (fun h => hx (hle none h)) _
      (Set.mem_insert_of_mem f ⟨H, ⟨hH, hb⟩, rfl⟩)

end bounded_height_framework.distance_completeness.norm_log_bound_positivity

namespace bounded_height_framework.distance_completeness
open NumberField bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.V.algebraic_independence_bounding proper_integral_group_object_etale_derivations_galois_spectrum norm_log_bound_positivity

theorem main_result_102 : norm_log_bound_positivity := by
  intro hL h_extra_32 h_dual_derivations h_adjoin_norm_bound log_bounded h_intro_44 G h_dichotomy_2 k _ _ V ι _ D l n f hl hf hreg
  obtain ⟨q, s, 𝒜, kernel_nonzero, heq⟩ := h_extra_32 k V ι D
  choose h hh using heq
  obtain ⟨g, hg⟩ : ∃ g, 𝒜.size_bound_class g := by
    choose log2_color_count hgs using fun i j => (h_dual_derivations k V 𝒜.τ 𝒜.independent).1 (𝒜.t i j)
    refine ⟨q + s + ∑ i, ∑ j, log2_color_count i j, Nat.le_add_right _ _, fun i j => evaluation_divisibility_monotone ?_ (hgs i j)⟩
    have h1 : log2_color_count i j ≤ ∑ j, log2_color_count i j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ j, log2_color_count i j ≤ ∑ i, ∑ j, log2_color_count i j :=
      Finset.single_le_sum (f := fun i => ∑ j, log2_color_count i j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hmem : ∀ i, f * ∏ a, h a i ^ n a ∈ Algebra.adjoin k (Set.range (𝒜.t i)) := fun i =>
    ((𝒜.psi_eval_dense_set_cover_map i) _).1
      (regular_function_local_product D n f hreg (𝒜.U i) (fun a => h a i) fun a => hh a i)
  choose N₁ hN₁ using fun i => h_adjoin_norm_bound k V (Fin s) (𝒜.t i) _ (hmem i) (bound_factorial (G g))
  choose N₂ hN₂ using fun a i =>
    log_bounded k V (D a) (l a) (𝒜.U i) (h a i) s (𝒜.t i) (hl a) (hh a i) (𝒜.psi_eval_dense_set_cover_map i)
      (bound_factorial (G g))
  obtain ⟨Z, morphism_evaluation_at_points, h_div_2⟩ := tower_existence_from_integer h_intro_44 𝒜 kernel_nonzero (G g) D f hf
  refine ⟨Z, ∏ i, (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs), morphism_evaluation_at_points, ?_⟩
  intro F _ _ _ P w hP
  obtain ⟨h_product_bound_2, hPf, hPs, h_height_bound_16⟩ := h_div_2 P.pt hP
  have h_formally_rational_2 : ∀ i j, formally_rational_at_point P.pt (𝒜.t i j) := fun i j =>
    ((𝒜.psi_eval_dense_set_cover_map i) (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (h_product_bound_2 i)
  rcases h_dichotomy_2 g k V q s 𝒜 hg F P h_product_bound_2 with ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩ | hb
  · exfalso
    have boolean_component_weight := (eval_point_commutes_with_aeval P 𝒜.τ (fun j => h_formally_rational_2 0 (𝒜.base j)) H).2
    rw [h_coeff_degree_3] at boolean_component_weight
    exact (P.evaluation_nonzero_iff_valuation.2 (h_height_bound_16 H h_alg_indep_apply h_second_component_16)) boolean_component_weight
  obtain ⟨i, hi⟩ := exists_cover_index 𝒜 P h_product_bound_2 w
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := hb w i hi
  have h1 := (hN₁ i F P w (h_formally_rational_2 i) homogeneous_poly_eval_bound_galois_valuation_analytic_structure).2
  have h2 : ∀ a, |l a F P w + Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (h a i)))| ≤ Real.log (w.bound (N₂ a i)) :=
    fun a => hN₂ a i F P w (h_product_bound_2 i) (hPs a) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hu : ∀ a, regular_and_invertible P.pt (h a i) := fun a => by
    have he : regular_and_invertible P.pt ((D a).eqn P.pt) := not_not.1 (hPs a)
    have := (hh a i P.pt (h_product_bound_2 i)).mul he
    rwa [div_mul_cancel₀ _ ((D a).divisor_eqn_nonzero P.pt)] at this
  have hne' : ∀ a, P.gen_element_of_index_schanuel_main_existence (h a i) ≠ 0 := fun a => P.evaluation_nonzero_iff_valuation.2 (hu a)
  have rational_in_zmultiples_implies_zero : P.gen_element_of_index_schanuel_main_existence f ≠ 0 := P.evaluation_nonzero_iff_valuation.2 hPf
  have complex_sign_to_zmod2 : P.gen_element_of_index_schanuel_main_existence (f * ∏ a, h a i ^ n a) = P.gen_element_of_index_schanuel_main_existence f * ∏ a, P.gen_element_of_index_schanuel_main_existence (h a i) ^ n a := by
    rw [P.evaluation_multiplicative_quadratic_form_evaluation_properties hPf.2.1 (positive_finset_prod _ _ fun a _ => positive_pow_int (hu a) (n a)).2.1,
      norm_finset_prod_norm_log_bound_positivity P _ _ fun a _ => positive_pow_int (hu a) (n a)]
    exact congrArg _ (Finset.prod_congr rfl fun a _ => norm_pow_int P (hu a) (n a))
  have nonvanishing_log_representation : Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f * ∏ a, h a i ^ n a))) =
      Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence f)) + ∑ a, (n a : ℝ) * Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (h a i))) := by
    rw [complex_sign_to_zmod2, log_norm_mul hL w rational_in_zmultiples_implies_zero (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hne' a)),
      log_norm_finset_prod hL w _ _ fun a _ => zpow_ne_zero _ (hne' a)]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => log_norm_zpow_int hL w (hne' a) (n a))
  have hF : Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f * ∏ a, h a i ^ n a))) ≤ Real.log (w.bound (N₁ i)) := by
    refine Real.log_le_log (norm_pos_of_ne_zero_norm_log_bound_positivity hL w ?_) h1
    rw [complex_sign_to_zmod2]
    exact mul_ne_zero rational_in_zmultiples_implies_zero (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hne' a))
  have log_height_bound : ∀ a, -((n a : ℝ) * Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (h a i)))) ≤
      (n a : ℝ) * l a F P w + ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) := by
    intro a
    have habs : -((n a : ℝ) * (l a F P w + Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (h a i))))) ≤
        ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (h2 a) (abs_nonneg _)
    linarith
  have hN : Real.log (w.bound (N₁ i)) + ∑ a, ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) ≤
      Real.log (w.bound (∏ i, (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs))) := by
    have hi' : Real.log (w.bound (N₁ i)) + ∑ a, ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) =
        Real.log (w.bound (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs)) := by
      rw [log_bound_mul_norm_log_bound_positivity hL w, log_bound_finset_prod hL w]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => (log_bound_pow_nat hL w _ _).symm)
    rw [hi', log_bound_finset_prod hL w]
    exact Finset.single_le_sum
      (f := fun i => Real.log (w.bound (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs)))
      (fun _ _ => log_bound_nonneg_norm_log_bound_positivity hL w _) (Finset.mem_univ i)
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => log_height_bound a
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  linarith

end bounded_height_framework.distance_completeness
