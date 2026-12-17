module
public import Proofs.finite_place_log_decomposition
import Proofs.number_field_height_extension

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.finite_place_log_height_decomposition

open MvPolynomial NumberField Height Module table_data

section Field

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

lemma minimal_polynomial_derivative_nonzero (sc_nnreal : L) :
    Polynomial.aeval sc_nnreal (Polynomial.derivative (minpoly ℚ sc_nnreal)) ≠ 0 :=
  (Algebra.IsSeparable.isSeparable ℚ sc_nnreal).aeval_derivative_ne_zero (minpoly.aeval ℚ sc_nnreal)

lemma sum_primes_log_bound {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {z : ℤ}
    (hz : z ≠ 0) : weighted_prime_log_sum_finite_place_log_height_decomposition S z ≤ Real.log |(z : ℝ)| := by
  have hdvd : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) →
      ∏ q ∈ T, q ^ padicValNat q z.natAbs ∣ z.natAbs := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T hp ih =>
      rw [Finset.prod_insert hp]
      have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
      have hpp : p.Prime := hT p (Finset.mem_insert_self p T)
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ pow_padicValNat_dvd (ih hT')
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp (hT' q hq)).mpr ?_)
      rintro rfl
      exact hp hq
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hd := hdvd S hS
  have hle : ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) ≤ (z.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hpos hd
  have prod_pos_2 : (0 : ℝ) < ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hd hpos
  have nonvanishing_log_representation : weighted_prime_log_sum_finite_place_log_height_decomposition S z = Real.log ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · unfold weighted_prime_log_sum_finite_place_log_height_decomposition
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Nat.cast_pow, Real.log_pow, padicValRat.of_int]
      simp [padicValInt]
    · intro q hq
      have := (hS q hq).pos
      positivity
  rw [nonvanishing_log_representation, show |(z : ℝ)| = (z.natAbs : ℝ) by simp]
  exact Real.log_le_log prod_pos_2 hle

lemma sum_primes_nat_abs_eq (S : Finset ℕ) (z : ℤ) :
    weighted_prime_log_sum_finite_place_log_height_decomposition S z = weighted_prime_log_sum_finite_place_log_height_decomposition S (z.natAbs : ℤ) := by
  unfold weighted_prime_log_sum_finite_place_log_height_decomposition
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [padicValRat.of_int, padicValRat.of_int]
  simp [padicValInt, Int.natAbs_abs]

lemma sum_primes_neg_one_zero (S : Finset ℕ) : weighted_prime_log_sum_finite_place_log_height_decomposition S (-1) = 0 := by
  unfold weighted_prime_log_sum_finite_place_log_height_decomposition
  refine Finset.sum_eq_zero fun q _ => ?_
  simp [padicValRat.neg]

lemma norm_derivative_discriminant_bound {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {c₀ : ℕ} {sc_nnreal : L}
    (h_log_height_bound_4 : IntermediateField.adjoin ℚ {sc_nnreal} = ⊤)
    (hint : ∃ θ : 𝓞 L, sc_nnreal = θ ∧ ∀ q ∈ S, padicValNat q
      (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) :
    weighted_prime_log_sum_finite_place_log_height_decomposition S (Algebra.norm ℚ (algebraMap L L'
        (Polynomial.aeval sc_nnreal (Polynomial.derivative (minpoly ℚ sc_nnreal))))) ≤
      finrank L L' * (Real.log |(discr L : ℝ)| + 2 * Real.log (c₀ + 1)) := by
  obtain ⟨θ, rfl, hθ⟩ := hint
  set c : L := Polynomial.aeval (θ : L) (Polynomial.derivative (minpoly ℚ (θ : L)))
  have hc0 : c ≠ 0 := minimal_polynomial_derivative_nonzero _
  have valuation_bound_submodule_2 : Algebra.norm ℚ c ≠ 0 := Algebra.norm_ne_zero_iff.mpr hc0
  have h_aux_3 : Algebra.norm ℚ (algebraMap L L' c) = Algebra.norm ℚ c ^ finrank L L' := by
    rw [← Algebra.norm_norm (S := L), Algebra.norm_algebraMap, map_pow]
  rw [h_aux_3, weighted_prime_count_pow hS valuation_bound_submodule_2]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h_is_integral_3 : IsIntegral ℚ (θ : L) := Algebra.IsIntegral.isIntegral _
  have h_is_integral_21 : IsIntegral ℤ θ := Algebra.IsIntegral.isIntegral θ
  let power_basis_adjoin := IntermediateField.adjoin.powerBasis h_is_integral_3
  let pb : PowerBasis ℚ L :=
    power_basis_adjoin.map ((IntermediateField.equivOfEq h_log_height_bound_4).trans IntermediateField.topEquiv)
  have hgen : pb.gen = (θ : L) := by
    simp [pb, power_basis_adjoin, IntermediateField.adjoin.powerBasis_gen]
  have h_dim_eq_3 : pb.dim = finrank ℚ L := pb.finrank.symm
  have minpoly_deg_eq_dim : (minpoly ℤ θ).natDegree = pb.dim := by
    have hfin := IntermediateField.adjoin.finrank h_is_integral_3
    rw [h_log_height_bound_4, IntermediateField.finrank_top'] at hfin
    rw [h_dim_eq_3, hfin, show (θ : L) = algebraMap (𝓞 L) L θ from rfl,
      minpoly.isIntegrallyClosed_eq_field_fractions ℚ L h_is_integral_21]
    exact ((minpoly.monic h_is_integral_21).natDegree_map _).symm
  have hrank : finrank ℤ (𝓞 L) = pb.dim := by rw [RingOfIntegers.rank, h_dim_eq_3]
  let B : Basis (Fin pb.dim) ℤ (𝓞 L) := Module.finBasisOfFinrankEq ℤ (𝓞 L) hrank
  set N : Submodule ℤ (𝓞 L) := (Algebra.adjoin ℤ {θ}).toSubmodule
  let bN : Basis (Fin pb.dim) ℤ N :=
    ((Algebra.adjoin.powerBasis' h_is_integral_21).basis.map
      (Subalgebra.toSubmoduleEquiv _).symm).reindex (finCongr minpoly_deg_eq_dim)
  have hb := Submodule.natAbs_det_basis_change B N bN
  have hcoe : ((↑) ∘ bN : Fin pb.dim → 𝓞 L) = fun j : Fin pb.dim => θ ^ (j : ℕ) := by
    funext j
    simp only [bN, Function.comp_apply, Basis.reindex_apply, Basis.map_apply,
      PowerBasis.coe_basis, Algebra.adjoin.powerBasis'_gen]
    change ((⟨θ, _⟩ : Algebra.adjoin ℤ {θ}) ^ ((finCongr minpoly_deg_eq_dim).symm j : ℕ) : 𝓞 L) = _
    simp
  rw [hcoe] at hb
  have hidx : (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index =
      (B.det fun j : Fin pb.dim => θ ^ (j : ℕ)).natAbs := by
    change Submodule.cardQuot N = _
    rw [Submodule.cardQuot_apply, ← hb]
  set P : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := B.toMatrix fun j => θ ^ (j : ℕ)
  have bounded_height_matrix : B.det (fun j : Fin pb.dim => θ ^ (j : ℕ)) = P.det := Basis.det_apply _ _
  let local_basis : Basis (Fin pb.dim) ℚ L := B.localizationLocalization ℚ (nonZeroDivisors ℤ) L
  have h_common_denom_2 : ∀ i, local_basis i = ((B i : 𝓞 L) : L) := fun i => by
    simp [local_basis, Basis.localizationLocalization_apply]
  have discrete_gaussian_lattice : (pb.basis : Fin pb.dim → L) =
      Matrix.vecMul local_basis ((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)) := by
    funext j
    rw [PowerBasis.coe_basis, hgen]
    have h := congrArg (fun z : 𝓞 L => (z : L)) (B.sum_toMatrix_smul_self
      (fun j : Fin pb.dim => θ ^ (j : ℕ)) j)
    change (θ : L) ^ (j : ℕ) = _
    rw [show (θ : L) ^ (j : ℕ) = ((θ ^ (j : ℕ) : 𝓞 L) : L) by push_cast; rfl, ← h]
    simp only [Matrix.vecMul, dotProduct, h_common_denom_2, P, Matrix.map_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, Int.coe_castRingHom, map_intCast, mul_comm]
  have discr_formula : Algebra.discr ℚ pb.basis = (P.det : ℚ) ^ 2 * (discr L : ℚ) := by
    rw [discrete_gaussian_lattice, Algebra.discr_of_matrix_vecMul,
      show (P.map (Int.castRingHom ℚ)).det = (P.det : ℚ) from
        ((Int.castRingHom ℚ).map_det P).symm,
      Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) L B, discr_eq_discr]
    rfl
  have house_pow_le_pow_house := Algebra.discr_powerBasis_eq_norm (K := ℚ) (L := L) pb
  rw [hgen, discr_formula] at house_pow_le_pow_house
  set k := finrank ℚ L * (finrank ℚ L - 1) / 2
  have hsq : ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hnorm : Algebra.norm ℚ c = (-1) ^ k * ((P.det : ℚ) ^ 2 * (discr L : ℚ)) := by
    rw [house_pow_le_pow_house, ← mul_assoc, hsq, one_mul]
  have hD0 : (discr L : ℚ) ≠ 0 := by exact_mod_cast discr_ne_zero L
  have h_scalar_det_zero : (P.det : ℚ) ≠ 0 := by
    intro h
    apply valuation_bound_submodule_2
    rw [hnorm, h]
    ring
  have bounded_dep_constant : weighted_prime_log_sum_finite_place_log_height_decomposition S ((-1) ^ k) = 0 := by
    rw [weighted_prime_count_pow hS (by norm_num), sum_primes_neg_one_zero, mul_zero]
  rw [hnorm, weighted_prime_count_mul hS (pow_ne_zero _ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h_scalar_det_zero) hD0),
    bounded_dep_constant, zero_add, weighted_prime_count_mul hS (pow_ne_zero _ h_scalar_det_zero) hD0, weighted_prime_count_pow hS h_scalar_det_zero]
  have h_det_prod_eq : P.det ≠ 0 := by exact_mod_cast h_scalar_det_zero
  have h_index_pos : 0 < (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index := by
    rw [hidx, bounded_height_matrix]
    exact Int.natAbs_pos.mpr h_det_prod_eq
  have hI : weighted_prime_log_sum_finite_place_log_height_decomposition S (P.det : ℚ) ≤ Real.log (c₀ + 1) := by
    have e : ((P.det.natAbs : ℤ) : ℚ) =
        (((Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) : ℚ) := by
      rw [hidx, bounded_height_matrix]
    rw [sum_primes_nat_abs_eq, e]
    refine weighted_prime_count_bound_by_padic_val hS (by exact_mod_cast h_index_pos) fun q hq => ?_
    rw [padicValInt.of_nat]
    exact hθ q hq
  have h_analytic_5 := sum_primes_log_bound hS (discr_ne_zero L)
  push_cast at hI h_analytic_5 ⊢
  linarith

lemma product_separation_lower_bound {C : ℝ} (z : ℂ) (s : Multiset ℂ)
    (hs : ∀ a ∈ s, Real.exp (-C) ≤ ‖z - a‖) :
    Real.exp (-(Multiset.card s : ℝ) * C) ≤ ‖(s.map (z - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons]
    have h1 := hs a (Multiset.mem_cons_self a s)
    have h2 := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have e : Real.exp (-((Multiset.card s + 1 : ℕ) : ℝ) * C) =
        Real.exp (-C) * Real.exp (-(Multiset.card s : ℝ) * C) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [e]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (norm_nonneg _)

omit [NumberField L'] in
lemma valuation_derivative_separation_bound {C : ℝ} (hC : 0 ≤ C) {sc_nnreal : L}
    (h_log_height_bound_4 : IntermediateField.adjoin ℚ {sc_nnreal} = ⊤)
    (hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ sc_nnreal - ψ sc_nnreal‖) (v : InfinitePlace L') :
    -(finrank ℚ L : ℝ) * C ≤
      Real.log
        (v (algebraMap L L' (Polynomial.aeval sc_nnreal (Polynomial.derivative (minpoly ℚ sc_nnreal))))) := by
  classical
  have hint : IsIntegral ℚ sc_nnreal := Algebra.IsIntegral.isIntegral sc_nnreal
  set P := minpoly ℚ sc_nnreal with hP
  set ψ : L →+* ℂ := v.embedding.comp (algebraMap L L')
  have hcomm : ∀ p : Polynomial ℚ, Polynomial.aeval (ψ sc_nnreal) p = ψ (Polynomial.aeval sc_nnreal p) := by
    intro p
    simpa using Polynomial.aeval_algHom_apply ψ.toRatAlgHom sc_nnreal p
  have boolean_component_weight : v (algebraMap L L' (Polynomial.aeval sc_nnreal (Polynomial.derivative P))) =
      ‖Polynomial.eval (ψ sc_nnreal) (Polynomial.derivative (P.map (algebraMap ℚ ℂ)))‖ := by
    rw [← InfinitePlace.norm_embedding_eq, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap, hcomm]
    rfl
  have hsplit : (P.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hmonic : (P.map (algebraMap ℚ ℂ)).Monic := (minpoly.monic hint).map _
  have kernel_nonzero : P.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have bounded_integral_power_and_root : ψ sc_nnreal ∈ (P.map (algebraMap ℚ ℂ)).roots := by
    rw [Polynomial.mem_roots kernel_nonzero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, hcomm,
      hP, minpoly.aeval, map_zero]
  have roots_nodup : (P.map (algebraMap ℚ ℂ)).roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ sc_nnreal))
  rw [boolean_component_weight, hsplit.eval_root_derivative hmonic bounded_integral_power_and_root]
  have hfac : ∀ a ∈ (P.map (algebraMap ℚ ℂ)).roots.erase (ψ sc_nnreal), Real.exp (-C) ≤ ‖ψ sc_nnreal - a‖ := by
    intro a ha
    rw [roots_nodup.mem_erase_iff] at ha
    obtain ⟨hane, ball_image_subset⟩ := ha
    have h_aeval_zero_12 : Polynomial.aeval a P = 0 := by
      rw [Polynomial.mem_roots kernel_nonzero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at ball_image_subset
      exact ball_image_subset
    let φ₀ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm
      ⟨a, Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, h_aeval_zero_12⟩⟩
    let ψ' : L →ₐ[ℚ] ℂ :=
      φ₀.comp ((IntermediateField.equivOfEq h_log_height_bound_4).trans IntermediateField.topEquiv).symm.toAlgHom
    have hψ' : ψ' sc_nnreal = a := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
    have hneq : ψ ≠ (ψ' : L →+* ℂ) := by
      intro h
      apply hane
      rw [← hψ']
      exact (congrArg (fun f : L →+* ℂ => f sc_nnreal) h).symm
    have := hsep ψ (ψ' : L →+* ℂ) hneq
    simpa [hψ'] using this
  have hb := product_separation_lower_bound (ψ sc_nnreal) _ hfac
  have hpos : 0 < ‖(((P.map (algebraMap ℚ ℂ)).roots.erase (ψ sc_nnreal)).map (ψ sc_nnreal - ·)).prod‖ :=
    lt_of_lt_of_le (Real.exp_pos _) hb
  rw [Real.le_log_iff_exp_le hpos]
  refine le_trans (Real.exp_le_exp.mpr ?_) hb
  have hcard : Multiset.card ((P.map (algebraMap ℚ ℂ)).roots.erase (ψ sc_nnreal)) ≤ finrank ℚ L :=
    (Multiset.card_erase_le).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_map _).le.trans (minpoly.natDegree_le sc_nnreal)))
  have : (Multiset.card ((P.map (algebraMap ℚ ℂ)).roots.erase (ψ sc_nnreal)) : ℝ) ≤ finrank ℚ L := by
    exact_mod_cast hcard
  nlinarith

omit [NumberField L] [NumberField L'] in
lemma aeval_cone_decomposition (𝒞 : Cone) (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.cone_eval_map s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.cone_combined_map t y) (𝒞.W f) := by
  classical
  set c := algebraMap L L' s
  set w : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt
  have hx : 𝒞.cone_eval_map s t y = fun v => c ^ w v * 𝒞.cone_combined_map t y v := by
    funext v
    rcases v with a | j <;> simp [Cone.cone_eval_map, Cone.cone_combined_map, w, c, map_mul]
  rw [hx]
  conv_lhs => rw [(𝒞.W f).as_sum]
  conv_rhs => rw [(𝒞.W f).as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = 𝒞.k₁ := 𝒞.is_weighted_homogeneous_2 f (mem_support_iff.mp hm)
  rw [aeval_monomial, aeval_monomial]
  have H_product_rule : (m.prod fun i k => (c ^ w i * 𝒞.cone_combined_map t y i) ^ k) =
      c ^ 𝒞.k₁ * m.prod fun i k => 𝒞.cone_combined_map t y i ^ k := by
    simp only [mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul]
    congr 1
    rw [← hw, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  rw [H_product_rule]
  ring

lemma log_height_scalar_mul {ι : Type} [Finite ι] {s : L} (hs : s ≠ 0) (t : ι → L) :
    logHeight (fun a => algebraMap L L' (s * t a)) = finrank L L' * logHeight t := by
  rw [← logHeight_smul_eq_logHeight t hs, ← bounded_height_framework.ring_localization_derivation.logHeight_extension_linear (L' := L') (s • t)]
  rfl

end Field

end bounded_height_framework.gaussian_theta_transformations.finite_place_log_height_decomposition
