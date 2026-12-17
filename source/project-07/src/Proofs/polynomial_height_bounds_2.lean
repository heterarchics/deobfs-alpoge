module
public import Proofs.diophantine_height_bounds
public import Proofs.height_extension_invariance
public import Proofs.polynomial_root_height_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
open NumberField Height Real Module Polynomial IntermediateField bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

namespace height_aeval_bounds

variable {F : Type} [Field F]

lemma absval_int_le_natAbs_absolute_value_height_bounds (v : AbsoluteValue F ℝ) (c : ℤ) : v (c : F) ≤ |(c : ℝ)| := by
  have hn : ∀ n : ℕ, v (n : F) ≤ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      exact (v.add_le _ _).trans (by rw [map_one]; linarith)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
  · push_cast; exact (hn _).trans (le_abs_self _)
  · push_cast; rw [map_neg_eq_map, abs_neg]; exact (hn _).trans (le_abs_self _)

lemma absval_aeval_bound (v : AbsoluteValue F ℝ) {σ : Type} [Fintype σ] {d : ℕ} (P : MvPolynomial σ ℤ)
    (hd : P.totalDegree ≤ d) (x : σ → F) :
    v (MvPolynomial.aeval x P) ≤ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) * ∏ i, max (v (x i)) 1 ^ d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [v.map_mul, v.map_prod]
  have hle : ∀ i, a i ≤ d := fun i => by
    have h1 := MvPolynomial.le_totalDegree ha
    have h2 := Finsupp.le_degree i a
    rw [Finsupp.degree_eq_sum] at h2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    omega
  gcongr
  · exact absval_int_le_natAbs_absolute_value_height_bounds v _
  · rw [v.map_pow]
    exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) (hle _))

lemma absval_aeval_bound_nonarchimedean {v : AbsoluteValue F ℝ} (boolean_component_weight : IsNonarchimedean v) {σ : Type} [Fintype σ]
    {d : ℕ} (P : MvPolynomial σ ℤ) (hd : P.totalDegree ≤ d) (x : σ → F) :
    v (MvPolynomial.aeval x P) ≤ ∏ i, max (v (x i)) 1 ^ d := by
  have hM : (1 : ℝ) ≤ ∏ i, max (v (x i)) 1 ^ d :=
    Finset.prod_induction _ (fun y => 1 ≤ y)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun _ _ => one_le_pow₀ (le_max_right _ _)
  rcases P.support.eq_empty_or_nonempty with h0 | kernel_nonzero
  · rw [MvPolynomial.support_eq_empty.1 h0, map_zero, map_zero]; linarith
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (boolean_component_weight.apply_sum_le_sup kernel_nonzero).trans (Finset.sup'_le _ _ fun a ha => ?_)
  have hle : ∀ i, a i ≤ d := fun i => by
    have h1 := MvPolynomial.le_totalDegree ha
    have h2 := Finsupp.le_degree i a
    rw [Finsupp.degree_eq_sum] at h2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    omega
  rw [v.map_mul, v.map_prod]
  have hc : v (algebraMap ℤ F (P.coeff a)) ≤ 1 := by
    rw [eq_intCast]
    exact boolean_component_weight.apply_intCast_le_one (by simp) (map_one v) (fun _ => map_neg_eq_map v _)
  calc v (algebraMap ℤ F (P.coeff a)) * ∏ i, v (x i ^ a i) ≤ 1 * ∏ i, max (v (x i)) 1 ^ d := by
        gcongr
        rw [v.map_pow]
        exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
          (pow_le_pow_right₀ (le_max_right _ _) (hle _))
    _ = _ := one_mul _


section uniform_derivation_witness
variable [AdmissibleAbsValues F]
open AdmissibleAbsValues Function

lemma finite_mul_support_sup_one (x : F) : (fun v : nonarchAbsVal ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [HasFiniteMulSupport]
  refine Set.Finite.subset (hasFiniteMulSupport hx) fun v boolean_component_weight ↦ ?_
  simp only [mem_mulSupport] at boolean_component_weight ⊢
  exact fun h ↦ boolean_component_weight (by rw [h, max_self])

lemma max_pow_identity {a : ℝ} (ha : 0 ≤ a) (d : ℕ) : max (a ^ d) 1 = max a 1 ^ d := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right h, one_pow, max_eq_right (pow_le_one₀ ha h)]
  · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]

lemma mul_height_aeval_bound {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ} (hP : basis_structure d h P)
    (hh : 0 ≤ h) (x : σ → F) :
    mulHeight₁ (MvPolynomial.aeval x P) ≤ exp h ^ totalWeight F * ∏ i, mulHeight₁ (x i ^ d) := by
  have hM : ∀ v : AbsoluteValue F ℝ, 1 ≤ ∏ i, max (v (x i ^ d)) 1 := fun v ↦ Finset.prod_induction _ (fun y ↦ 1 ≤ y)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun _ _ ↦ le_max_right _ _
  have hrw : ∀ v : AbsoluteValue F ℝ, ∏ i, max (v (x i)) 1 ^ d = ∏ i, max (v (x i ^ d)) 1 := fun v ↦
    Finset.prod_congr rfl fun i _ ↦ by rw [v.map_pow, max_pow_identity (v.nonneg _)]
  have arch : ∀ v : AbsoluteValue F ℝ, max (v (MvPolynomial.aeval x P)) 1 ≤ exp h * ∏ i, max (v (x i ^ d)) 1 := by
    intro v
    refine max_le ?_ ((hM v).trans (le_mul_of_one_le_left (by linarith [hM v]) (one_le_exp_iff.2 hh)))
    rw [← hrw]
    exact (absval_aeval_bound v P hP.1 x).trans (by gcongr; exact hP.2)
  have padic_ultrametric_inequality : ∀ v : nonarchAbsVal (K := F), max (v.val (MvPolynomial.aeval x P)) 1 ≤
      ∏ i, max (v.val (x i ^ d)) 1 := by
    intro v
    refine max_le ?_ (hM v.val)
    rw [← hrw]
    exact absval_aeval_bound_nonarchimedean (isNonarchimedean _ v.prop) P hP.1 x
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ fun i _ ↦ finite_mul_support_sup_one (x i ^ d), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦ arch v
  · exact finprod_le_finprod₀ (finite_mul_support_sup_one _) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun i ↦ finite_mul_support_sup_one _) _) padic_ultrametric_inequality


lemma logHeight1_aeval_bound {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ}
    (hP : basis_structure d h P) (hh : 0 ≤ h) (x : σ → F) :
    logHeight₁ (MvPolynomial.aeval x P) ≤ totalWeight F * h + d * ∑ i, logHeight₁ (x i) := by
  have hpos : ∀ i, 0 < mulHeight₁ (x i ^ d) := fun i ↦ mulHeight₁_pos _
  rw [logHeight₁_eq_log_mulHeight₁]
  calc log (mulHeight₁ _) ≤ log (exp h ^ totalWeight F * ∏ i, mulHeight₁ (x i ^ d)) :=
        log_le_log (mulHeight₁_pos _) (mul_height_aeval_bound hP hh x)
    _ = _ := by
        rw [log_mul (by positivity) (Finset.prod_ne_zero_iff.2 fun i _ ↦ (hpos i).ne'), log_pow, log_exp,
          log_prod (fun i _ ↦ (hpos i).ne'), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← logHeight₁_eq_log_mulHeight₁, logHeight₁_pow]


end uniform_derivation_witness

lemma height_aeval_bound_number_field [NumberField F] {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ}
    (hP : basis_structure d h P) (hh : 0 ≤ h) (x : σ → F) :
    ht (MvPolynomial.aeval x P) ≤ h + d * ∑ i, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := logHeight1_aeval_bound hP hh x
  rw [totalWeight_eq_finrank] at key
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ hd, add_mul, mul_div_assoc', div_mul_cancel₀ _ hd.ne']
  linarith

instance finite_set_adjoin_is_number_field (S : Set (AlgebraicClosure ℚ)) [Finite S] : NumberField (adjoin ℚ S) where
  to_finiteDimensional := finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x

def height_height_aeval_bounds (x : AlgebraicClosure ℚ) : ℝ := ht (AdjoinSimple.gen ℚ x)

lemma height_eq_gen_height {E : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField E] (x : E) :
    ht x = height_height_aeval_bounds x := by
  have hle : ℚ⟮(x : AlgebraicClosure ℚ)⟯ ≤ E := adjoin_simple_le_iff.2 x.2
  let : Algebra ℚ⟮(x : AlgebraicClosure ℚ)⟯ E := (inclusion hle).toRingHom.toAlgebra
  rw [height_height_aeval_bounds, ← valuation_height_bounds_4.height_invariant_under_extension (L := E) (AdjoinSimple.gen ℚ (x : AlgebraicClosure ℚ))]
  rfl

lemma height_zero_height_aeval_bounds : height_height_aeval_bounds 0 = 0 := by
  rw [height_height_aeval_bounds, show AdjoinSimple.gen ℚ (0 : AlgebraicClosure ℚ) = 0 from Subtype.ext (AdjoinSimple.coe_gen ℚ 0)]
  simp [ht]

lemma adjoin_range_self {σ : Type} [Finite σ] (x : σ → AlgebraicClosure ℚ) :
    adjoin ℚ (Set.range fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x))) = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  have is_unit_preserved_under_ring_map : (adjoin ℚ (Set.range fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))).map
      (adjoin ℚ (Set.range x)).val = adjoin ℚ (Set.range x) := by
    rw [adjoin_map, ← Set.range_comp]
    rfl
  have hy : (y : AlgebraicClosure ℚ) ∈ (adjoin ℚ (Set.range fun i ↦
      (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))).map (adjoin ℚ (Set.range x)).val := by
    rw [is_unit_preserved_under_ring_map]; exact y.2
  obtain ⟨z, hz, hzy⟩ := hy
  rwa [show z = y from Subtype.ext hzy] at hz

lemma adjoin_root_degree_bound {m : ℕ} (u : Fin m → AlgebraicClosure ℚ) (t : AlgebraicClosure ℚ)
    (p : (adjoin ℚ (Set.range u))[X]) (hp : p ≠ 0) (existence_special_eigenvector : aeval t p = 0) :
    finrank ℚ (adjoin ℚ (Set.range u ∪ {t})) ≤ finrank ℚ (adjoin ℚ (Set.range u)) * p.natDegree := by
  rw [← adjoin_adjoin_left]
  change finrank ℚ (adjoin (adjoin ℚ (Set.range u)) {t}) ≤ _
  have hint : IsIntegral (adjoin ℚ (Set.range u)) t := (Algebra.IsIntegral.isIntegral (R := ℚ) t).tower_top
  have : FiniteDimensional (adjoin ℚ (Set.range u)) (adjoin (adjoin ℚ (Set.range u)) {t}) :=
    adjoin.finiteDimensional hint
  rw [← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range u)), adjoin.finrank hint]
  gcongr
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ t hp existence_special_eigenvector)

lemma aeval_comp_algebra_map {σ : Type} (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (ξ : σ → E) :
    (algebraMap E (AlgebraicClosure ℚ)).comp (MvPolynomial.aeval (R := ℤ) ξ).toRingHom =
      (MvPolynomial.aeval (R := ℤ) fun i ↦ (ξ i : AlgebraicClosure ℚ)).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r ↦ by simp) fun i ↦ ?_
  change algebraMap E (AlgebraicClosure ℚ) (MvPolynomial.aeval ξ (MvPolynomial.X i)) =
    MvPolynomial.aeval (fun i ↦ (ξ i : AlgebraicClosure ℚ)) (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rfl

lemma ht_polynomial_root_bound [NumberField F] {n : ℕ} (hn : 0 < n) {a : F} (ha : a ≠ 0) (b : ℕ → F) (t : F)
    (hrel : a * t ^ n + ∑ i ∈ Finset.range n, b i * t ^ i = 0) :
    ht t ≤ Real.log n + ∑ i ∈ Finset.range n, ht (b i / a) := by
  have hx : t ^ n + ∑ i ∈ Finset.range n, b i / a * t ^ i = 0 := by
    have : t ^ n + ∑ i ∈ Finset.range n, b i / a * t ^ i = a⁻¹ * (a * t ^ n + ∑ i ∈ Finset.range n, b i * t ^ i) := by
      rw [mul_add, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp
    rw [this, hrel, mul_zero]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h := valuation_height_bounds_4.heights_valuations_kahler.polynomial_root_height_bounds.log_height_quartic_root_bound hn (fun i ↦ b i / a) t hx
  rw [totalWeight_eq_finrank] at h
  unfold ht
  rw [div_le_iff₀ hd, add_mul, Finset.sum_mul]
  simp_rw [div_mul_cancel₀ _ hd.ne']
  linarith

variable (G : ℕ → ℕ)

lemma succ_construction (elim : coefficient_degree_bounds G) {m g X : ℕ} {h : ℝ} {I : Set (MvPolynomial (Fin (m + 1)) ℤ)} (hm : m + 1 ≤ g)
    (h_g_le_x : G g ≤ X) (h_thousand_le : g ≤ G g) (hh : 0 ≤ h) (hS : ∀ f ∈ I, basis_structure g h f) (kernel_nonzero : ∃ f ∈ I, f ≠ 0)
    (hz : ∃ u : Fin (m + 1) → AlgebraicClosure ℚ, common_zero_of_integer_set I u)
    (ih : ∀ (h' : ℝ) (I' : Set (MvPolynomial (Fin m) ℤ)), 0 ≤ h' → (∀ f ∈ I', basis_structure (G g) h' f) →
      (∃ u : Fin m → AlgebraicClosure ℚ, common_zero_of_integer_set I' u) → ∃ u : Fin m → AlgebraicClosure ℚ, common_zero_of_integer_set I' u ∧
        finrank ℚ (adjoin ℚ (Set.range u)) ≤ X ∧ ∀ i, height_height_aeval_bounds (u i) ≤ X * (1 + h')) :
    ∃ v : Fin (m + 1) → AlgebraicClosure ℚ, common_zero_of_integer_set I v ∧ finrank ℚ (adjoin ℚ (Set.range v)) ≤ X * g ∧
      ∀ i, height_height_aeval_bounds (v i) ≤ 13 * (X : ℝ) ^ 5 * (1 + h) := by
  obtain ⟨c, P, a, I', hc, ha, hlead, total_coeff_degree, h_deg, hI', house_zero_eq_zero_house_function_and_theta_polynomials⟩ := elim g m h I (by omega) hh hS kernel_nonzero
  obtain ⟨u₀, h_u0_le_u⟩ := hz
  have hw : common_zero_of_integer_set I' fun i ↦ u₀ i.succ - c i * u₀ 0 := by
    refine ((house_zero_eq_zero_house_function_and_theta_polynomials _ _).1 (u₀ 0) ?_).1
    convert h_u0_le_u using 1
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  obtain ⟨u, hu, unit_mul_nat_degree, h_induction_conclusion⟩ := ih _ I' (by positivity) hI' ⟨_, hw⟩
  obtain ⟨t, hvt⟩ := (house_zero_eq_zero_house_function_and_theta_polynomials _ u).2 inferInstance hu
  have bounded_integral_power_and_root := ((house_zero_eq_zero_house_function_and_theta_polynomials _ u).1 t hvt).2
  have h_find_spec : P.coeff P.natDegree = MvPolynomial.C a := hlead
  refine ⟨_, hvt, ?_, ?_⟩
  ·
    set K := adjoin ℚ (Set.range u)
    let extended_dimension_count : Fin m → K := fun i ↦ ⟨u i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    let p : K[X] := P.map (MvPolynomial.aeval (R := ℤ) extended_dimension_count).toRingHom
    have hp : p ≠ 0 := by
      intro h0
      have := congrArg (fun q : K[X] ↦ q.coeff P.natDegree) h0
      simp only [p, coeff_map, h_find_spec, coeff_zero] at this
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at this
      exact ha this
    have existence_special_eigenvector : aeval t p = 0 := by
      rw [aeval_def, eval₂_map, aeval_comp_algebra_map K extended_dimension_count]
      exact bounded_integral_power_and_root
    calc finrank ℚ (adjoin ℚ (Set.range (Fin.cons t fun i ↦ u i + c i * t : Fin (m + 1) → AlgebraicClosure ℚ)))
        ≤ finrank ℚ (adjoin ℚ (Set.range u ∪ {t})) := by
          refine finrank_le_of_le_right (adjoin_le_iff.2 ?_)
          rintro _ ⟨j, rfl⟩
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · exact subset_adjoin ℚ _ (Or.inr rfl)
          · simp only [Fin.cons_succ]
            exact add_mem (subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩))
              (mul_mem (_root_.natCast_mem _ _) (subset_adjoin ℚ _ (Or.inr rfl)))
      _ ≤ finrank ℚ K * p.natDegree := adjoin_root_degree_bound u t p hp existence_special_eigenvector
      _ ≤ X * g := Nat.mul_le_mul unit_mul_nat_degree ((natDegree_map_le).trans total_coeff_degree)
  ·
    set E := adjoin ℚ (Set.range u ∪ {t})
    let sub_zero_one : Fin m → E := fun i ↦ ⟨u i, subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)⟩
    let finrank_eigenspace_bound_and_ker_condition : E := ⟨t, subset_adjoin ℚ _ (Or.inr rfl)⟩
    set n := P.natDegree with n_def
    let b : ℕ → E := fun i ↦ MvPolynomial.aeval sub_zero_one (P.coeff i)
    have number_field_height_bound_main : b n = (a : E) := by
      show MvPolynomial.aeval sub_zero_one (P.coeff n) = _
      rw [h_find_spec, MvPolynomial.aeval_C, eq_intCast]
    have homogeneous_form_eval_diophantine_approximation_main_2 : P.eval₂ (MvPolynomial.aeval (R := ℤ) sub_zero_one).toRingHom finrank_eigenspace_bound_and_ker_condition = 0 := by
      apply (algebraMap E (AlgebraicClosure ℚ)).injective
      rw [hom_eval₂, aeval_comp_algebra_map E sub_zero_one, map_zero]
      exact bounded_integral_power_and_root
    have hrel : (a : E) * finrank_eigenspace_bound_and_ker_condition ^ n + ∑ i ∈ Finset.range n, b i * finrank_eigenspace_bound_and_ker_condition ^ i = 0 := by
      rw [eval₂_eq_sum_range, Finset.sum_range_succ] at homogeneous_form_eval_diophantine_approximation_main_2
      rw [← number_field_height_bound_main, add_comm]
      exact homogeneous_form_eval_diophantine_approximation_main_2
    have h_root_set : (a : E) ≠ 0 := Int.cast_ne_zero.2 ha
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at hrel
        simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero] at hrel
        exact absurd hrel h_root_set
      · exact h0
    have hX1 : 1 ≤ X := by omega
    have x_le_shift : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hgr : (g : ℝ) ≤ X := by exact_mod_cast h_thousand_le.trans h_g_le_x
    have h_extra_38 : (G g : ℝ) ≤ X := by exact_mod_cast h_g_le_x
    have h_m_le_n : (m : ℝ) ≤ X := by exact_mod_cast (by omega : m ≤ X)
    have hnr : (n : ℝ) ≤ X := by exact_mod_cast total_coeff_degree.trans (h_thousand_le.trans h_g_le_x)
    have hk : (1 : ℝ) ≤ 1 + h := by linarith
    have hp2 : (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 5 := pow_le_pow_right₀ x_le_shift (by norm_num)
    have nonneg_eight_m0 : (X : ℝ) ^ 4 ≤ (X : ℝ) ^ 5 := pow_le_pow_right₀ x_le_shift (by norm_num)
    have hp1 : (X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
    have p_ge_five : (X : ℝ) ^ 5 ≤ (X : ℝ) ^ 5 * (1 + h) := le_mul_of_one_le_right (by positivity) hk
    have u_exists_x : ∀ j, ht (sub_zero_one j) ≤ 2 * (X : ℝ) ^ 2 * (1 + h) := fun j ↦ by
      rw [height_eq_gen_height]
      refine (h_induction_conclusion j).trans ?_
      have : (G g : ℝ) * (1 + h) ≤ X * (1 + h) := by gcongr
      nlinarith
    have hsum : ∑ j, ht (sub_zero_one j) ≤ 2 * (X : ℝ) ^ 3 * (1 + h) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ u_exists_x j).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (0 : ℝ) ≤ 2 * (X : ℝ) ^ 2 * (1 + h) := by positivity
      nlinarith
    have hb : ∀ i, ht (b i) ≤ 3 * (X : ℝ) ^ 4 * (1 + h) := fun i ↦ by
      refine (height_aeval_bound_number_field (h_deg i) (by positivity) sub_zero_one).trans ?_
      have h1 : (g : ℝ) * ∑ j, ht (sub_zero_one j) ≤ X * (2 * (X : ℝ) ^ 3 * (1 + h)) :=
        mul_le_mul hgr hsum (Finset.sum_nonneg fun j _ ↦ height_nonneg_height_reduction_main_theorem _) (by positivity)
      have h2 : (X : ℝ) ≤ X ^ 4 := by nlinarith
      nlinarith
    have ha' : ht (a : E) ≤ 3 * (X : ℝ) ^ 4 * (1 + h) := by
      rw [← number_field_height_bound_main]
      exact hb n
    have all_t_in_e : ht finrank_eigenspace_bound_and_ker_condition ≤ 7 * (X : ℝ) ^ 5 * (1 + h) := by
      refine (ht_polynomial_root_bound hn h_root_set b finrank_eigenspace_bound_and_ker_condition hrel).trans ?_
      have nonvanishing_log_representation : Real.log n ≤ X := (Real.log_le_sub_one_of_pos (by exact_mod_cast hn)).trans (by linarith)
      have hs : ∑ i ∈ Finset.range n, ht (b i / a) ≤ n * (6 * (X : ℝ) ^ 4 * (1 + h)) := by
        refine (Finset.sum_le_card_nsmul _ _ (6 * (X : ℝ) ^ 4 * (1 + h)) fun i _ ↦
          (valuation_height_bounds_4.ht_div_le _ _).trans (by linarith [hb i, ha'])).trans ?_
        rw [Finset.card_range, nsmul_eq_mul]
      have : (n : ℝ) * (6 * (X : ℝ) ^ 4 * (1 + h)) ≤ X * (6 * (X : ℝ) ^ 4 * (1 + h)) := by gcongr
      nlinarith
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [Fin.cons_zero]
      rw [show t = ((finrank_eigenspace_bound_and_ker_condition : E) : AlgebraicClosure ℚ) from rfl, ← height_eq_gen_height]
      nlinarith
    · simp only [Fin.cons_succ]
      rw [show u i + c i * t = ((sub_zero_one i + (c i : E) * finrank_eigenspace_bound_and_ker_condition : E) : AlgebraicClosure ℚ) by push_cast; rfl,
        ← height_eq_gen_height]
      have hc' : ht ((c i : ℕ) : E) ≤ X := by
        rw [← Int.cast_natCast, valuation_height_bounds_4.ht_int_eq_log_max]
        have hcg : ((c i : ℤ) : ℝ) ≤ X := by
          push_cast
          exact (Nat.cast_le.2 (hc i)).trans hgr
        have hpos : (0 : ℝ) < max |((c i : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
        refine (Real.log_le_sub_one_of_pos hpos).trans ?_
        rw [abs_of_nonneg (by positivity)]
        have := max_le hcg x_le_shift
        linarith
      have linear_le_tower : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      calc ht (sub_zero_one i + (c i : E) * finrank_eigenspace_bound_and_ker_condition) ≤ ht (sub_zero_one i) + ht ((c i : E) * finrank_eigenspace_bound_and_ker_condition) + Real.log 2 := valuation_height_bounds_4.ht_add_le_valuation_height_bounds_5 _ _
        _ ≤ ht (sub_zero_one i) + (ht ((c i : ℕ) : E) + ht finrank_eigenspace_bound_and_ker_condition) + Real.log 2 := by gcongr; exact valuation_height_bounds_4.ht_mul_le_valuation_height_bounds_5 _ _
        _ ≤ 13 * (X : ℝ) ^ 5 * (1 + h) := by
          have e1 : (X : ℝ) ^ 2 * (1 + h) ≤ (X : ℝ) ^ 5 * (1 + h) := by gcongr
          have e2 : (X : ℝ) ≤ (X : ℝ) ^ 5 := hp1.trans hp2
          have eval_rename_sum_inr_eq_aeval_map : (1 : ℝ) ≤ (X : ℝ) ^ 5 := x_le_shift.trans e2
          linarith [u_exists_x i]

lemma elimination_iterated_bound (hG : good_function_structure_probabilistic_independence_bounds G) (elim : coefficient_degree_bounds G) : ∀ (m g : ℕ) (h : ℝ) (I : Set (MvPolynomial (Fin m) ℤ)),
    m ≤ g → 0 ≤ h → (∀ f ∈ I, basis_structure g h f) → (∃ u : Fin m → AlgebraicClosure ℚ, common_zero_of_integer_set I u) →
      ∃ u : Fin m → AlgebraicClosure ℚ, common_zero_of_integer_set I u ∧ finrank ℚ (adjoin ℚ (Set.range u)) ≤ G^[3 * m + 1] g ∧
        ∀ i, height_height_aeval_bounds (u i) ≤ G^[3 * m + 1] g * (1 + h) := by
  intro m
  induction m with
  | zero =>
    intro g h I _ _ _ hz
    obtain ⟨u, hu⟩ := hz
    refine ⟨u, hu, ?_, fun i ↦ i.elim0⟩
    rw [Set.range_eq_empty, adjoin_empty, IntermediateField.finrank_bot]
    have := hG.sum_le_iterate_bound (3 * 0 + 1) g
    omega
  | succ m ih =>
    intro g h I hm hh hS hz
    have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ G^[3 * (m + 1) + 1] g := by
      have := hG.sum_le_iterate_bound (3 * (m + 1) + 1) g
      omega
    by_cases kernel_nonzero : ∃ f ∈ I, f ≠ 0
    · have hX : G^[3 * m + 1] (G g) = G^[3 * m + 2] g := (Function.iterate_succ_apply G (3 * m + 1) g).symm
      have h_g_le_x : G g ≤ G^[3 * m + 1] (G g) := hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg _ _
      obtain ⟨v, boolean_component_weight, total_coeff_degree, h_approx_bound_10⟩ := succ_construction G elim (X := G^[3 * m + 1] (G g)) hm h_g_le_x (hG.lower_tail_sup g).le hh hS kernel_nonzero hz
        fun h' I' hh' hS' hz' ↦ ih (G g) h' I' (by have := (hG.lower_tail_sup g).le; omega) hh' hS' hz'
      rw [hX] at total_coeff_degree h_approx_bound_10
      have indep_transfer_2 : G^[3 * m + 2] g * g ≤ G^[3 * m + 3] g := hG.entropy_subadditive le_rfl (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg _ _)
      have h2 : G^[3 * m + 2] g + G^[3 * m + 2] g ≤ G^[3 * m + 3] g := hG.c_plus_8_le_C le_rfl le_rfl
      have reduction_coordinate_height_dichotomy : 6 ≤ G^[3 * m + 3] g := by
        have := hG.up (hG.thousand_le_double_iterate g) (by omega : 2 ≤ 3 * m + 3)
        omega
      have house_pow_le_pow_house : (G^[3 * m + 2] g + G^[3 * m + 2] g) ^ 6 ≤ G^[3 * (m + 1) + 1] g := hG.two_pow_q_le_C h2 reduction_coordinate_height_dichotomy
      refine ⟨v, boolean_component_weight, total_coeff_degree.trans (indep_transfer_2.trans (hG.iterate_monotone_in_exponent_height_bounds_transfer (by omega) le_rfl)), fun i ↦ (h_approx_bound_10 i).trans ?_⟩
      have hr : (13 : ℝ) * (G^[3 * m + 2] g : ℝ) ^ 5 ≤ G^[3 * (m + 1) + 1] g := by
        have h1 : (1 : ℝ) ≤ G^[3 * m + 2] g := by
          have := hG.sum_le_iterate_bound (3 * m + 2) g
          exact_mod_cast (by omega : 1 ≤ G^[3 * m + 2] g)
        have hc : ((G^[3 * m + 2] g + G^[3 * m + 2] g) ^ 6 : ℕ) ≤ (G^[3 * (m + 1) + 1] g : ℝ) := by
          exact_mod_cast house_pow_le_pow_house
        push_cast at hc
        have h5 : (0 : ℝ) ≤ (G^[3 * m + 2] g : ℝ) ^ 5 := by positivity
        nlinarith
      gcongr
    · push Not at kernel_nonzero
      have hbot : adjoin ℚ (Set.range (0 : Fin (m + 1) → AlgebraicClosure ℚ)) = ⊥ := by
        refine adjoin_eq_bot_iff.2 ?_
        rintro _ ⟨i, rfl⟩
        exact zero_mem _
      refine ⟨0, fun f hf ↦ by rw [kernel_nonzero f hf, map_zero], ?_, fun i ↦ ?_⟩
      · rw [hbot, IntermediateField.finrank_bot]
        exact house_one_le_one_house_function_and_theta_polynomials
      · rw [Pi.zero_apply, height_zero_height_aeval_bounds]
        positivity

lemma height_bound_rename_height_aeval_bounds {σ τ : Type} (e : σ ≃ τ) {g : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ} (hP : basis_structure g h P) :
    basis_structure g h (MvPolynomial.rename e P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le _ _).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective e.injective,
    Finset.sum_image fun a _ b _ hab ↦ Finsupp.mapDomain_injective e.injective hab]
  simp_rw [MvPolynomial.coeff_rename_mapDomain _ e.injective]
  exact hP.2

end height_aeval_bounds

open height_aeval_bounds in
theorem main_theorem_diophantine_counting_height_bounds_3 (G G' : ℕ → ℕ) (hG : level_relation 1 G G') (facts : heights_valuations_kahler.discriminant_and_height_bound G) (elim : coefficient_degree_bounds G) :
    height_aeval_bounds G' := by
  intro g h σ _ I hcard hh hS hz
  classical
  obtain ⟨u₀, h_u0_le_u⟩ := hz
  set m := Fintype.card σ
  let e : σ ≃ Fin m := Fintype.equivFin σ
  obtain ⟨w, hw, total_coeff_degree, h_approx_bound_10⟩ := elimination_iterated_bound G hG.1 elim m g h (MvPolynomial.rename e '' I) hcard hh
    (by rintro _ ⟨f, hf, rfl⟩; exact height_bound_rename_height_aeval_bounds e (hS f hf))
    ⟨u₀ ∘ e.symm, by
      rintro _ ⟨f, hf, rfl⟩
      rw [MvPolynomial.aeval_rename]
      convert h_u0_le_u f hf
      funext i
      simp⟩
  set u : σ → AlgebraicClosure ℚ := w ∘ e
  have hr : Set.range u = Set.range w := e.surjective.range_comp w
  set N := G^[3 * m + 1] g
  set E := adjoin ℚ (Set.range u)
  let sub_zero_one : σ → E := fun i ↦ ⟨u i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hd : finrank ℚ E ≤ N := by
    show finrank ℚ (adjoin ℚ (Set.range u)) ≤ N
    rw [hr]
    exact total_coeff_degree
  have hdr : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have htu : ∀ i, ht (sub_zero_one i) ≤ N * (1 + h) := fun i ↦ by
    rw [height_eq_gen_height]
    exact h_approx_bound_10 (e i)
  have h_thousand_le := hG.1
  have h_level_relation_3 : ∀ k ≤ 3 * m + 3, G^[k] g ≤ G' g := fun k hk ↦ by
    have hsq : 3 * g + 3 ≤ (g + 2) ^ (g + 2) :=
      (by nlinarith : 3 * g + 3 ≤ (g + 2) ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h_iterate_bound_26 : 3 * m + 3 ≤ G^[99] g :=
      (by omega : 3 * m + 3 ≤ 3 * g + 3).trans (hsq.trans ((h_thousand_le.2 g).trans (h_thousand_le.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (j := 99) (by omega) le_rfl)))
    have := hG.2 g
    rw [Function.iterate_one] at this
    exact (h_thousand_le.iterate_monotone_in_exponent_height_bounds_transfer hk le_rfl).trans ((h_thousand_le.iterate_le_bounded_iterate (h_iterate_bound_26.trans' le_rfl)).trans this)
  have hN1 : 1 + N ≤ G^[3 * m + 2] g := h_thousand_le.c_plus_8_le_C (by have := h_thousand_le.sum_le_iterate_bound (3 * m + 1) g; omega) le_rfl
  have g_le_n : G N = G^[3 * m + 2] g := (Function.iterate_succ_apply' G (3 * m + 1) g).symm
  have H_product_rule : G N * (1 + N) ≤ G' g := (h_thousand_le.entropy_subadditive (g_le_n.le) hN1).trans (h_level_relation_3 _ le_rfl)
  have hNN : N * N ≤ G' g := (h_thousand_le.entropy_subadditive le_rfl le_rfl).trans (h_level_relation_3 _ (by omega))
  have h_param_bound_5 : N ≤ G' g := h_level_relation_3 _ (by omega)
  refine ⟨E, inferInstance, inferInstance, sub_zero_one, ⟨hd.trans h_param_bound_5, ?_⟩, ?_, fun i ↦ ?_⟩
  · have hdisc := (facts E).1 (Set.range sub_zero_one) (N * (1 + h)) (adjoin_range_self u) (by positivity)
      (by rintro _ ⟨i, rfl⟩; exact htu i)
    refine hdisc.trans ?_
    have h_log_height_bound_6 : (G (finrank ℚ E) : ℝ) ≤ G N := by exact_mod_cast h_thousand_le.1 hd
    have hc : ((G N * (1 + N) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast H_product_rule
    push_cast at hc
    have term_tavyeb : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    calc (G (finrank ℚ E) : ℝ) * (1 + N * (1 + h)) ≤ G N * ((1 + N) * (1 + h)) := by
          gcongr
          nlinarith
      _ = G N * (1 + N) * (1 + h) := by ring
      _ ≤ G' g * (1 + h) := by gcongr
  · intro f hf
    apply (algebraMap E (AlgebraicClosure ℚ)).injective
    have := congrArg (fun φ : MvPolynomial σ ℤ →+* AlgebraicClosure ℚ ↦ φ f) (aeval_comp_algebra_map E sub_zero_one)
    simp only [RingHom.comp_apply] at this
    rw [map_zero]
    refine this.trans ?_
    have h0 := hw _ ⟨f, hf, rfl⟩
    rw [MvPolynomial.aeval_rename] at h0
    exact h0
  · have h1 : logHeight₁ (sub_zero_one i) = finrank ℚ E * ht (sub_zero_one i) := by
      rw [ht]
      field_simp
    rw [h1]
    have hc : ((N * N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hNN
    push_cast at hc
    have term_kqjcra : (finrank ℚ E : ℝ) ≤ N := by exact_mod_cast hd
    calc (finrank ℚ E : ℝ) * ht (sub_zero_one i) ≤ N * (N * (1 + h)) :=
          mul_le_mul term_kqjcra (htu i) (height_nonneg_height_reduction_main_theorem _) (Nat.cast_nonneg _)
      _ = N * N * (1 + h) := by ring
      _ ≤ G' g * (1 + h) := by gcongr
end valuation_height_bounds_4.diophantine_counting_height_bounds
