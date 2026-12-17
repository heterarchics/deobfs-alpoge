import Proofs.valuation_product_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.A
open Matrix Finset Filter Topology almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit Polynomial IntermediateField
open frobenius_lift_framework (rule_entry)

section
variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] {π g g' : Matrix ι ι R}
def predicate_monotone_in_radius_v2 (π g : Matrix ι ι R) : Matrix ι ι R := 1 + (g - 1) * π
theorem mul_padic_convergence_and_perturbation (i : π * π = π) (c : π * g' = g' * π) : predicate_monotone_in_radius_v2 π (g * g') = predicate_monotone_in_radius_v2 π g * predicate_monotone_in_radius_v2 π g' := by
  have : π * ((g' - 1) * π) = (g' - 1) * π := by rw [← mul_assoc, mul_sub, c, mul_one, sub_mul, sub_mul, mul_assoc, i, one_mul]
  simp only [predicate_monotone_in_radius_v2, add_mul, mul_add, mul_one, one_mul, mul_assoc, this]
  noncomm_ring
theorem pow_padic_convergence_and_perturbation (i : π * π = π) (c : π * g = g * π) (m : ℕ) : predicate_monotone_in_radius_v2 π (g ^ m) = predicate_monotone_in_radius_v2 π g ^ m := by
  induction m with
  | zero => simp [predicate_monotone_in_radius_v2]
  | succ m ih => rw [pow_succ, pow_succ, mul_padic_convergence_and_perturbation i c, ih]
theorem det_map_x {S : Type} [CommRing S] (f : R →+* S) : f (predicate_monotone_in_radius_v2 π g).det = (predicate_monotone_in_radius_v2 (π.map f) (g.map f)).det := by
  rw [f.map_det, predicate_monotone_in_radius_v2, map_add, map_mul, map_sub, map_one]; rfl
end

section
variable {F ι : Type} [NormedField F] [CharZero F] [Fintype ι] {l : ℕ} [hl : Fact l.Prime] {t t' s s' : F}
def AuxiliaryDataStructure (l : ℕ) (t s : F) : Prop := Tendsto (fun k : ℕ => ((l : F) ^ k)⁻¹ * (t ^ l ^ k - 1)) atTop (𝓝 s)
theorem pow_ne_zero_2 (k : ℕ) : (l : F) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
omit [CharZero F] hl in
theorem tendsto_one_zero : AuxiliaryDataStructure l (1 : F) 0 := by simp [AuxiliaryDataStructure]
variable (l1 : ‖(l : F)‖ < 1)
include l1
theorem AuxiliaryDataStructure.one_2 (h : AuxiliaryDataStructure l t s) : Tendsto (fun k : ℕ => t ^ l ^ k) atTop (𝓝 1) := by
  simpa [mul_inv_cancel_left₀ (pow_ne_zero_2 (F := F) (l := l) _)] using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one l1).mul h).add_const 1
theorem AuxiliaryDataStructure.mul (h : AuxiliaryDataStructure l t s) (h' : AuxiliaryDataStructure l t' s') : AuxiliaryDataStructure l (t * t') (s + s') := by
  have := h.add ((h.one_2 l1).mul h')
  rw [one_mul] at this
  exact this.congr fun k => by rw [mul_pow]; ring
theorem AuxiliaryDataStructure.pow_bound_bounded_arithmetic_instances_2 (h : AuxiliaryDataStructure l t s) (m : ℤ) : AuxiliaryDataStructure l (t ^ m) (m * s) := by
  have t0 : t ≠ 0 := fun z => one_ne_zero (tendsto_nhds_unique (h.one_2 l1) (by
    simp only [z, zero_pow (pow_ne_zero _ hl.out.ne_zero)]; exact tendsto_const_nhds))
  have i : AuxiliaryDataStructure l t⁻¹ (-s) := by
    have := (((h.one_2 l1).inv₀ one_ne_zero).mul h).neg
    rw [inv_one, one_mul] at this
    exact this.congr fun k => by have := pow_ne_zero (l ^ k) t0; rw [inv_pow]; field_simp; ring
  induction m using Int.induction_on with
  | zero => simpa using tendsto_one_zero
  | succ m ih => rw [zpow_add_one₀ t0, Int.cast_add, Int.cast_one, add_one_mul]; exact ih.mul l1 h
  | pred m ih => rw [zpow_sub_one₀ t0, Int.cast_sub, Int.cast_one, sub_one_mul, sub_eq_add_neg (_ * s)]; exact ih.mul l1 i
theorem prod_2 {t s : ι → F} (h : ∀ i, AuxiliaryDataStructure l (t i) (s i)) (m : ι → ℤ) : AuxiliaryDataStructure l (∏ i, t i ^ m i) (∑ i, m i * s i) := by
  classical
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => exact tendsto_one_zero
  | insert i S n ih => rw [prod_insert n, sum_insert n]; exact ((h i).pow_bound_bounded_arithmetic_instances_2 l1 _).mul l1 ih
theorem AuxiliaryDataStructure.fin [IsUltrametricDist F] (h : AuxiliaryDataStructure l t 0) : ∃ m, 0 < m ∧ t ^ m = 1 := by
  have p_adic_prime_nonzero : 0 < ‖(l : F)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hl.out.ne_zero)
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_iff_norm_sub_tendsto_zero.1 (h.one_2 l1)).eventually_lt_const p_adic_prime_nonzero)
  have st : ∀ x : F, ‖x - 1‖ < ‖(l : F)‖ → ‖x ^ l - 1‖ = ‖(l : F)‖ * ‖x - 1‖ := fun x a => by
    have p : ∀ i : ℕ, ‖x ^ i - 1‖ < ‖(l : F)‖ ∧ ‖∑ j ∈ range i, x ^ j - i‖ < ‖(l : F)‖ := fun i => by
      induction i with
      | zero => simpa using hl.out.ne_zero
      | succ i ih =>
        rw [show x ^ (i + 1) - 1 = (x - 1) * (x ^ i - 1) + (x - 1) + (x ^ i - 1) by ring, sum_range_succ, Nat.cast_succ,
          add_sub_add_comm]
        exact ⟨(IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
          (((norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (ih.1.trans l1).le)).trans_lt a) a)) ih.1),
          (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ih.2 ih.1)⟩
    rw [← geom_sum_mul, norm_mul, ← sub_add_cancel (∑ j ∈ range l, x ^ j) l, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (p l).2.ne, max_eq_right (p l).2.le]
  have c : ∀ k, K ≤ k → ‖((l : F) ^ k)⁻¹ * (t ^ l ^ k - 1)‖ = ‖((l : F) ^ K)⁻¹ * (t ^ l ^ K - 1)‖ := fun k a => by
    induction k, a using Nat.le_induction with
    | base => rfl
    | succ k a ih =>
      rw [← ih, pow_succ l, pow_mul, norm_mul, st _ (hK k a), pow_succ, mul_inv, norm_mul, norm_mul, norm_inv (l : F), mul_assoc,
        inv_mul_cancel_left₀ p_adic_prime_nonzero.ne']
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K, fun k a => (c k a).symm⟩)) h.norm
  exact ⟨_, pow_pos hl.out.pos K, sub_eq_zero.1 ((mul_eq_zero.1 (norm_eq_zero.1 (this.trans norm_zero))).resolve_left
    (inv_ne_zero (pow_ne_zero_2 K)))⟩
variable [DecidableEq ι] {π g X : Matrix ι ι F}
theorem det_tendsto_scaled_minus_one (h : Tendsto (fun k : ℕ => ((l : F) ^ k)⁻¹ • (g ^ l ^ k - 1)) atTop (𝓝 X)) (i : π * π = π) (c : π * g = g * π) :
    AuxiliaryDataStructure l (predicate_monotone_in_radius_v2 π g).det (X * π).trace := by
  obtain ⟨q, e⟩ : ∃ q : C(F × Matrix ι ι F, F), ∀ ε Y, (1 + ε • Y).det = 1 + Y.trace * ε + q (ε, Y) * ε ^ 2 := ⟨_, fun ε Y => by
    have := congrArg ((Pi.evalRingHom _ (ε, Y)).comp ContinuousMap.coeFnRingHom) (det_one_add_smul
      (⟨Prod.fst, continuous_fst⟩ : C(F × Matrix ι ι F, F)) (of fun i j => ⟨fun p => p.2 i j, continuous_snd.matrix_elem i j⟩))
    rw [RingHom.map_det, map_add, map_one, map_add, map_add, map_one, map_mul, map_mul, map_pow, trace, map_sum] at this
    exact this⟩
  have z := tendsto_pow_atTop_nhds_zero_of_norm_lt_one l1
  have y := h.mul_const π
  have := ((continuous_id.matrix_trace.tendsto _).comp y).add (((q.continuous.tendsto _).comp (z.prodMk_nhds y)).mul z)
  rw [mul_zero, add_zero] at this
  refine this.congr fun k => ?_
  have := pow_ne_zero_2 (F := F) (l := l) k
  rw [← det_pow, ← pow_padic_convergence_and_perturbation i c, predicate_monotone_in_radius_v2, ← smul_inv_smul₀ this (_ * π), e, ← smul_mul_assoc]
  simp only [Function.comp, id]
  field_simp; ring
omit l1 in
theorem eigenvector_tendsto_scaled_minus_one (h : Tendsto (fun k : ℕ => ((l : F) ^ k)⁻¹ • (g ^ l ^ k - 1)) atTop (𝓝 X)) (p : π ≠ 0) (e : g * π = t • π)
    (e' : X * π = s • π) : AuxiliaryDataStructure l t s := by
  obtain ⟨i, j, p⟩ : ∃ i j, π i j ≠ 0 := by by_contra! z; exact p (Matrix.ext z)
  have w : ∀ m : ℕ, g ^ m * π = t ^ m • π := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, e, mul_smul_comm, ih, smul_smul, pow_succ']
  have := (((continuous_id.matrix_elem i j).tendsto _).comp (h.mul_const π)).div_const (π i j)
  rw [id, e', Matrix.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ p] at this
  exact this.congr fun k => by
    simp only [Function.comp, id, smul_mul_assoc, sub_mul, w, one_mul, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp
end

theorem hensel_lemma_style {ι : Type} [Fintype ι] {V W : Submodule ℂ (ι → ℂ)} (h : ∀ σ : fixed_weight_structure, ∀ v ∈ V, σ ∘ v ∈ V)
    (k : ∀ m : ι → ℤ, Int.cast ∘ m ∈ V → Int.cast ∘ m ∈ W) : V ≤ W := fun v m => by
  classical
  induction' e : (univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on with n ih generalizing v
  have lt : ∀ w ∈ V, (∀ i, v i = 0 → w i = 0) → ∀ i, v i ≠ 0 → w i = 0 → w ∈ W := fun w a b i c d => ih _ (e ▸ card_lt_card
    ⟨monotone_filter_right _ fun i _ => mt (b i), fun z => (mem_filter.1 (z (mem_filter.2 ⟨mem_univ i, c⟩))).2 d⟩) w a rfl
  rcases eq_or_ne v 0 with rfl | v0
  · exact zero_mem _
  obtain ⟨i, gl_inverse_right_action⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 v0
  by_cases c : ∀ (σ : fixed_weight_structure) j, σ (v j / v i) = v j / v i
  · choose q hq using fun j => mem_bot.1 (galois_descent ⊥ fun σ _ => c σ j)
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
    choose z hz using hd
    have : Int.cast ∘ z = ((d.1 : ℂ) / v i) • v := _root_.funext fun j => by
      have := congrArg (algebraMap ℚ ℂ) (hz j)
      rw [map_zsmul, hq, zsmul_eq_mul, eq_intCast, map_intCast] at this
      exact this.trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)
    exact (W.smul_mem_iff (div_ne_zero (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d.2)) gl_inverse_right_action)).1 (this ▸ k z (this ▸ V.smul_mem _ m))
  push Not at c
  obtain ⟨σ, j, c⟩ := c
  obtain ⟨w, a, b⟩ : ∃ w ∈ V, ∀ j, w j = σ (v j / v i) - v j / v i :=
    ⟨_, sub_mem (h σ _ (V.smul_mem (v i)⁻¹ m)) (V.smul_mem (v i)⁻¹ m), fun j => by simp [div_eq_inv_mul]⟩
  have z : ∀ j, v j = 0 → w j = 0 := fun j x => by simp [b, x]
  have composed_polynomial_evaluation : w j ≠ 0 := b j ▸ sub_ne_zero.2 c
  exact sub_add_cancel v ((v j / w j) • w) ▸ add_mem (lt _ (sub_mem m (V.smul_mem _ a)) (fun j x => by simp [x, z j x]) j
    (mt (z j) composed_polynomial_evaluation) (by simp [composed_polynomial_evaluation])) (W.smul_mem _ (lt w a z i gl_inverse_right_action (by simp [b, gl_inverse_right_action])))
theorem proj_second_component {y : ℂ} (a : IsAlgebraic ℚ y) (h : ∀ q, q.Prime → ∃ w : rule_entry q, ∀ σ : fixed_weight_structure, w.ν (σ y) ≤ 1) (h' : ∀ σ : fixed_weight_structure, ‖σ y‖ = 1)
    (h3 : ∀ w : rule_entry 3, w.ν (y - 1) ≤ w.ν 3) : y = 1 := by
  have := adjoin.finiteDimensional a.isIntegral
  obtain ⟨t, t0, e⟩ := kron_id (A := X) (B := 1) (mem_adjoin_simple_self ℚ y) (by simpa using h) (by simpa using h')
  obtain ⟨w, -⟩ := primitive_root_relative_compactness Nat.prime_three
  exact root_of_unity_valuation_rigidity w t y t0 (by simpa using e) (h3 w)
theorem det_is_involution {n : ℕ} {γ : sq_matrix n ℤ} {κ π : sq_matrix n ℂ} (h3 : congruent_mod_n 3 γ 1) (kappa_injective : κ.det ≠ 0)
    (o : (γ.map (Int.cast : ℤ → ℂ))ᵀ * κ * γ.map (Int.cast : ℤ → ℂ) = κ) (i : π * π = π)
    (c : π * γ.map (Int.cast : ℤ → ℂ) = γ.map (Int.cast : ℤ → ℂ) * π)
    (a : ∀ σ : fixed_weight_structure, (π.map σ)ᵀ * κ = κ * (π.map σ).map (starRingEnd ℂ)) : (predicate_monotone_in_radius_v2 π (γ.map Int.cast)).det = 1 := by
  choose B hB using h3
  have e : γ.map (Int.cast : ℤ → ℂ) - 1 = (3 : ℂ) • (of B).map (Int.cast : ℤ → ℂ) := Matrix.ext fun i j => by
    simpa [one_apply] using congrArg (Int.cast : ℤ → ℂ) (hB i j)
  have I : IsIntegral ℤ (((predicate_monotone_in_radius_v2 π (γ.map Int.cast)).det - 1) / 3) := by
    rw [det_eq_prod_roots_charpoly]
    refine Multiset.prod_induction (fun x : ℂ => IsIntegral ℤ ((x - 1) / 3)) _ (fun _ _ => integral_combination_product_minus_one (integral_of_nat 3) three_ne_zero)
      (by simpa using isIntegral_zero) fun b m => ?_
    obtain ⟨z, z0, w⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ b).symm.trans (isRoot_of_mem_roots m))
    replace w : (γ.map Int.cast - 1) *ᵥ π *ᵥ z = (b - 1) • z := by
      rw [sub_mulVec, predicate_monotone_in_radius_v2, add_mulVec, one_mulVec, ← mulVec_mulVec, ← sub_sub, sub_eq_zero] at w
      rw [← w, sub_smul, one_smul]; exact congrArg (· - z) (_root_.funext fun i => by simp [mulVec_diagonal])
    rcases eq_or_ne (b - 1) 0 with x | x
    · rw [x, zero_div]; exact isIntegral_zero
    have p : π *ᵥ z = z := smul_right_injective _ x (by
      simp only [← mulVec_smul, ← w, mulVec_mulVec, ← mul_assoc, mul_sub, c, mul_one, sub_mul, one_mul]
      rw [mul_assoc, i])
    rw [p, e, smul_mulVec, ← eq_inv_smul_iff₀ three_ne_zero, smul_smul, ← div_eq_inv_mul] at w
    refine ⟨_, (of B).charpoly_monic, (smul_eq_zero.1 ((congrArg (· • z) (eval₂_eq_eval_map _)).trans ((aeval_eigenvector_eigenvalue_galois_descent_and_valuation_bounds w _).symm.trans
      ?_))).resolve_right z0⟩
    rw [← charpoly_map, show (of B).map (algebraMap ℤ ℂ) = (of B).map Int.cast from rfl, aeval_self_charpoly, zero_mulVec]
  have J := (I.mul (integral_of_nat 3)).add isIntegral_one
  rw [Nat.cast_ofNat, div_mul_cancel₀ _ three_ne_zero, sub_add_cancel] at J
  refine proj_second_component (J.tower_top.isAlgebraic) (fun q p => (primitive_root_relative_compactness p).imp fun w _ σ => integral_in_valuation_subring w (map_isIntegral_int σ J)) (fun σ => ?_) fun w =>
    (div_le_one₀ (w.ν.pos three_ne_zero)).1 (map_div₀ w.ν _ _ ▸ integral_in_valuation_subring w I)
  have m : ∀ f : ℂ →+* ℂ, (γ.map Int.cast).map f = γ.map Int.cast := fun f => Matrix.ext fun _ _ => map_intCast f _
  replace i := congrArg ((starRingEnd ℂ).comp σ.toRingHom).mapMatrix i
  replace c := congrArg ((starRingEnd ℂ).comp σ.toRingHom).mapMatrix c
  simp only [map_mul, RingHom.mapMatrix_apply, m] at i c
  have d := (det_map_x σ.toRingHom).trans (congrArg (fun x => (predicate_monotone_in_radius_v2 (π.map σ) x).det) (m _))
  have d' := (det_map_x ((starRingEnd ℂ).comp σ.toRingHom) (π := π)).trans 
    (congrArg (fun x => (predicate_monotone_in_radius_v2 (π.map ((starRingEnd ℂ).comp σ.toRingHom)) x).det) (m _))
  replace a : (π.map σ)ᵀ * κ = κ * π.map ((starRingEnd ℂ).comp σ.toRingHom) := a σ
  generalize π.map ((starRingEnd ℂ).comp σ.toRingHom) = ρ at i c a d'
  generalize γ.map (Int.cast : ℤ → ℂ) = G at *
  obtain ⟨H, x⟩ := ((isUnit_iff_isUnit_det G).2 (right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne (o.symm ▸ kappa_injective))).isUnit).exists_right_inv
  have : (predicate_monotone_in_radius_v2 (π.map σ) G)ᵀ * κ * predicate_monotone_in_radius_v2 ρ G = κ := by
    have c' : ρ * H = H * ρ := by rw [← one_mul (ρ * H), ← mul_eq_one_comm.1 x, mul_assoc, ← mul_assoc G, ← c, mul_assoc, x, mul_one]
    rw [show (predicate_monotone_in_radius_v2 (π.map σ) G)ᵀ * κ = κ * predicate_monotone_in_radius_v2 ρ H by
      rw [predicate_monotone_in_radius_v2, predicate_monotone_in_radius_v2, transpose_add, transpose_mul, transpose_sub, transpose_one, add_mul, mul_assoc, sub_mul, show Gᵀ * κ = κ * H by
        rw [← congrArg (· * H) o, mul_assoc, x, mul_one], mul_sub, ← mul_assoc, one_mul, a, mul_assoc, c']
      noncomm_ring, mul_assoc, ← mul_padic_convergence_and_perturbation i c, mul_eq_one_comm.1 x, predicate_monotone_in_radius_v2, sub_self, zero_mul, add_zero, mul_one]
  replace this := congrArg (fun x => ‖x.det‖) this
  simp only [det_mul, det_transpose, ← d, ← d', norm_mul, RingHom.comp_apply, RCLike.norm_conj] at this
  rw [mul_right_comm, mul_eq_right₀ (norm_ne_zero_iff.2 kappa_injective), mul_self_eq_one_iff] at this
  exact this.resolve_right (neg_one_lt_zero.trans_le (norm_nonneg _)).ne'

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.A
