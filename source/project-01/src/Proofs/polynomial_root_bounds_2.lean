module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open _root_.bounded_height_framework_2.gaussian_theta_transformations.Dual Polynomial
open scoped NNReal

namespace polynomial_root_bounds

variable (w : Valuation ℂ ℝ≥0)

theorem iterate_contraction_bound {a b : ℂ} {ε : ℝ≥0} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) ≤ ε) (k : ℕ) :
    w (a ^ k - b ^ k) ≤ ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [map_mul]; exact (mul_le_mul' ha ih).trans_eq (one_mul ε)
    · rw [map_mul, map_pow]; exact (mul_le_mul' h (pow_le_one' hb k)).trans_eq (mul_one ε)

theorem product_difference_bound_polynomial_root_bounds {ι : Type*} (s : Finset ι) {f g : ι → ℂ} {ε : ℝ≥0} (hf : ∀ i ∈ s, w (f i) ≤ 1)
    (hg : ∀ i ∈ s, w (g i) ≤ 1) (h : ∀ i ∈ s, w (f i - g i) ≤ ε) :
    w (∏ i ∈ s, f i - ∏ i ∈ s, g i) ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : f j * ∏ i ∈ s, f i - g j * ∏ i ∈ s, g i =
        f j * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f j - g j) * ∏ i ∈ s, g i := by ring
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [map_mul]
      refine (mul_le_mul' (hf j (Finset.mem_insert_self j s)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi)) fun i hi => h i (Finset.mem_insert_of_mem hi))).trans_eq ?_
      exact one_mul ε
    · rw [map_mul, map_prod]
      refine (mul_le_mul' (h j (Finset.mem_insert_self j s))
        (Finset.prod_le_one fun i hi => hg i (Finset.mem_insert_of_mem hi))).trans_eq (mul_one ε)

theorem polynomial_eval_bound_polynomial_root_bounds {P : ℂ[X]} {x : ℂ} (hP : ∀ i, w (P.coeff i) ≤ 1) (hx : w x ≤ 1) : w (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  exact w.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hP i) (pow_le_one' hx i)

theorem monic_root_bound {P : ℂ[X]} (hm : P.Monic) (hP : ∀ i, w (P.coeff i) ≤ 1) {x : ℂ} (hx : P.IsRoot x) :
    w x ≤ 1 := by
  have hc : (P.coeffs : Set ℂ) ⊆ w.integer := fun c hc => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    exact hP i
  refine (Valuation.integer.integers w).mem_of_integral ⟨P.toSubring w.integer hc, (monic_toSubring _ _ _).2 hm, ?_⟩
  rw [eval₂_eq_eval_map, show algebraMap w.integer ℂ = w.integer.subtype from rfl, map_toSubring]
  exact hx

theorem bezout_relation_evaluation {R : Type*} [CommRing R] {Φ a b : R[X]} {r : R} (h : a * Φ + b * derivative Φ = C r)
    (e : R →+* ℂ) {x : ℂ} (hx : (Φ.map e).IsRoot x) :
    (b.map e).eval x * (Φ.map e).derivative.eval x = e r := by
  have h' := congrArg (fun p => (p.map e).eval x) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul, eval_C,
    ← derivative_map] at h'
  rwa [hx.eq_zero, mul_zero, zero_add] at h'

theorem derivative_root_separation_bound {P : ℂ[X]} (hm : P.Monic) (hP : ∀ i, w (P.coeff i) ≤ 1) {y y' : ℂ}
    (hy : P.IsRoot y) (hy' : P.IsRoot y') (kernel_nonzero : y' ≠ y) : w (P.derivative.eval y) ≤ w (y - y') := by
  classical
  have hmem : y' ∈ P.roots.erase y := (Multiset.mem_erase_of_ne kernel_nonzero).2 ((mem_roots hm.ne_zero).2 hy')
  rw [(IsAlgClosed.splits P).eval_root_derivative hm ((mem_roots hm.ne_zero).2 hy),
    ← Multiset.cons_erase hmem, Multiset.map_cons, Multiset.prod_cons, map_mul]
  refine mul_le_of_le_one_right' ?_
  rw [map_multiset_prod, Multiset.map_map]
  refine (Multiset.prod_map_le_prod_map _ (fun _ => (1 : ℝ≥0)) fun γ hγ => ?_).trans_eq (by simp)
  have hγ : P.IsRoot γ :=
    (mem_roots hm.ne_zero).1 (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hγ))
  exact w.map_sub_le (monic_root_bound w hm hP hy) (monic_root_bound w hm hP hγ)

theorem approximate_root_existence {P : ℂ[X]} (hm : P.Monic) {y : ℂ} {c : ℝ≥0} (hc : 0 < c) (kernel_nonzero : P.roots ≠ 0)
    (fderiv_of_smooth_map_differentiable : ∀ β, P.IsRoot β → c ≤ w (P.derivative.eval β)) (hy : w (P.eval y) ≤ c ^ 2) :
    ∃ β, P.IsRoot β ∧ w (y - β) ≤ c := by
  classical
  obtain ⟨β, hβ, exists_orthogonal_nilpotent_element⟩ := P.roots.toFinset.exists_min_image (fun γ => w (y - γ))
    (Multiset.toFinset_nonempty.2 kernel_nonzero)
  rw [Multiset.mem_toFinset] at hβ
  have beta_is_root : P.IsRoot β := (mem_roots hm.ne_zero).1 hβ
  refine ⟨β, beta_is_root, ?_⟩
  have hsplit := IsAlgClosed.splits P
  have hQ : c ≤ w (((P.roots.erase β).map (y - ·)).prod) := by
    refine (fderiv_of_smooth_map_differentiable β beta_is_root).trans ?_
    rw [hsplit.eval_root_derivative hm hβ, map_multiset_prod, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    refine Multiset.prod_map_le_prod_map _ _ fun γ hγ => ?_
    have hγ' : w (y - β) ≤ w (y - γ) := exists_orthogonal_nilpotent_element γ (Multiset.mem_toFinset.2 (Multiset.mem_of_mem_erase hγ))
    have e : β - γ = (β - y) + (y - γ) := by ring
    simp only [Function.comp_apply]
    rw [e]
    exact w.map_add_le ((w.map_sub_swap β y).trans_le hγ') le_rfl
  have hP : w (P.eval y) = w (y - β) * w (((P.roots.erase β).map (y - ·)).prod) := by
    rw [hsplit.eval_eq_prod_roots_of_monic hm, ← Multiset.cons_erase hβ, Multiset.map_cons, Multiset.prod_cons,
      map_mul, Multiset.cons_erase hβ]
  by_contra hlt
  rw [not_le] at hlt
  have : c * c < w (P.eval y) := by
    rw [hP]
    exact (mul_lt_mul_of_pos_right hlt hc).trans_le (mul_le_mul' le_rfl hQ)
  exact absurd (hy.trans_lt' (by rwa [sq])) (lt_irrefl _)

variable [Algebra dual_algebraic_closure_Q ℂ]

theorem mv_polynomial_eval_bound_polynomial_root_bounds {σ : Type*} {P : MvPolynomial σ dual_algebraic_closure_Q} {x : σ → ℂ}
    (hP : ∀ d, w (algebraMap dual_algebraic_closure_Q ℂ (P.coeff d)) ≤ 1) (hx : ∀ i, w (x i) ≤ 1) :
    w (MvPolynomial.aeval x P) ≤ 1 := by
  rw [P.as_sum, map_sum]
  refine w.map_sum_le fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  exact mul_le_one' (hP d) (Finset.prod_le_one fun i _ => by rw [map_pow]; exact pow_le_one' (hx i) _)

theorem mv_polynomial_eval_difference_bound {σ : Type*} {P : MvPolynomial σ dual_algebraic_closure_Q} {x x' : σ → ℂ} {ε : ℝ≥0}
    (hP : ∀ d, w (algebraMap dual_algebraic_closure_Q ℂ (P.coeff d)) ≤ 1) (hx : ∀ i, w (x i) ≤ 1) (hx' : ∀ i, w (x' i) ≤ 1)
    (h : ∀ i, w (x i - x' i) ≤ ε) : w (MvPolynomial.aeval x P - MvPolynomial.aeval x' P) ≤ ε := by
  rw [P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine w.map_sum_le fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, ← mul_sub, map_mul, Finsupp.prod, Finsupp.prod]
  refine (mul_le_mul' (hP d) (product_difference_bound_polynomial_root_bounds w _ (fun i _ => by rw [map_pow]; exact pow_le_one' (hx i) _)
    (fun i _ => by rw [map_pow]; exact pow_le_one' (hx' i) _) fun i _ => iterate_contraction_bound w (hx i) (hx' i) (h i) _)).trans_eq ?_
  exact one_mul ε

theorem ring_equiv_fixes_aeval {L' : intermediate_field_Q_abelian_variety_classification} {τ : ℂ ≃+* ℂ} (hτ : is_g_invariant_measurable τ L') {G : ℕ} {u : Fin G → ℂ} (hu : ∀ i, τ (u i) = u i)
    {P : MvPolynomial (Fin G) dual_algebraic_closure_Q} (hP : ∀ d, P.coeff d ∈ L') : τ (MvPolynomial.aeval u P) = MvPolynomial.aeval u P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  congr 1
  · exact hτ ⟨_, hP d⟩
  · exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hu]

end polynomial_root_bounds

open polynomial_root_bounds in
public theorem valuation_independence_implies_galois_fixed_point : valuation_algebraic_independence_characterization → valuation_fixed_point_under_galois := by
  intro hg _ L L' G δ n u₀ l Φ J _ θ s w T u y hE hn existence_n_tau hroots hθ hT hu hy
  obtain ⟨-, complex_sign_to_zmod2, hint, -⟩ := (hg s (Fin G × J)).2 w T hT
  have hC : ∀ c : dual_algebraic_closure_Q, IsIntegral ℤ c → w (algebraMap dual_algebraic_closure_Q ℂ c) ≤ 1 := fun c hc => (complex_sign_to_zmod2 c).trans_le (hint c hc)
  have norm_sq_le_bound : w (n : ℂ) = s.v (n : dual_algebraic_closure_Q) := by rw [← map_natCast (algebraMap dual_algebraic_closure_Q ℂ) n, complex_sign_to_zmod2]
  set c := s.v (n : dual_algebraic_closure_Q)
  have h_is_integral_22 : ∀ z : ℤ, IsIntegral ℤ (z : dual_algebraic_closure_Q) := fun z => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := dual_algebraic_closure_Q) (x := z))
  have hc1 : c ≤ 1 := hint _ (by simpa using h_is_integral_22 n)
  have hc0 : 0 < c := pos_iff_ne_zero.2 fun h => hn (by exact_mod_cast (s.v.zero_iff.1 h))
  have log_height_division_bound : ∀ x : dual_algebraic_closure_Q, is_integral_multiple x n → c ≤ s.v x := by
    rintro x ⟨c', hc', hxc⟩
    calc c = s.v x * s.v c' := by rw [← map_mul, hxc]
      _ ≤ s.v x := mul_le_of_le_one_right' (hint c' hc')
  have h_t_upper_bound : ∀ k, w (T k) ≤ 1 := fun k => by
    have h := hT (MvPolynomial.X k)
    simp [MvPolynomial.support_X] at h
    exact h.le
  have h_u0_le_u : ∀ i, w (u₀ i : ℂ) ≤ 1 := fun i => by
    rw [← map_intCast (algebraMap dual_algebraic_closure_Q ℂ)]; exact hC _ (h_is_integral_22 _)
  have hdiff : ∀ i, w (u i - u₀ i) ≤ c ^ 2 := fun i => by
    rw [hu i, add_sub_cancel_left, map_mul, map_pow, norm_sq_le_bound]
    refine mul_le_of_le_one_right' (w.map_sum_le fun j _ => ?_)
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (hC _ (hθ j)) (h_t_upper_bound _)
  have w_u_le_one : ∀ i, w (u i) ≤ 1 := fun i => by
    rw [← add_sub_cancel (u₀ i : ℂ) (u i)]
    exact w.map_add_le (h_u0_le_u i) ((hdiff i).trans (pow_le_one' hc1 2))
  have lower : ∀ P : MvPolynomial (Fin G) dual_algebraic_closure_Q, is_integral_multiple (ring_hom_from_pq u₀ P) n → c ≤ w (MvPolynomial.aeval u P) := by
    intro P hP
    let f : Fin G → MvPolynomial (Fin G × J) dual_algebraic_closure_Q := fun i => MvPolynomial.C (u₀ i : dual_algebraic_closure_Q) +
      MvPolynomial.C ((n : dual_algebraic_closure_Q) ^ 2) * ∑ j, MvPolynomial.C (θ j) * MvPolynomial.X (i, j)
    have hf : (fun i => MvPolynomial.aeval T (f i)) = u := by
      funext i
      simp [f, hu i, Algebra.smul_def]
    have h0 : (MvPolynomial.bind₁ f P).coeff 0 = ring_hom_from_pq u₀ P := by
      have h := MvPolynomial.eval₂Hom_bind₁ (RingHom.id dual_algebraic_closure_Q) 0 f P
      have rational_in_zmultiples_implies_zero : (fun i => MvPolynomial.eval₂Hom (RingHom.id dual_algebraic_closure_Q) 0 (f i)) = fun i => (u₀ i : dual_algebraic_closure_Q) := by
        funext i; simp [f]
      rw [rational_in_zmultiples_implies_zero] at h
      refine Eq.trans ?_ h
      change _ = MvPolynomial.eval 0 _
      rw [MvPolynomial.eval_zero]; rfl
    have kernel_nonzero : (MvPolynomial.bind₁ f P).coeff 0 ≠ 0 := by
      rw [h0]; rintro h
      obtain ⟨c', -, hPc⟩ := hP
      rw [h, zero_mul] at hPc
      exact hn (by exact_mod_cast hPc.symm)
    calc c ≤ s.v (ring_hom_from_pq u₀ P) := log_height_division_bound _ hP
      _ = s.v ((MvPolynomial.bind₁ f P).coeff 0) := by rw [h0]
      _ ≤ (MvPolynomial.bind₁ f P).support.sup fun d => s.v ((MvPolynomial.bind₁ f P).coeff d) :=
        Finset.le_sup (f := fun d => s.v ((MvPolynomial.bind₁ f P).coeff d)) (MvPolynomial.mem_support_iff.2 kernel_nonzero)
      _ = w (MvPolynomial.aeval u P) := by rw [← hT, MvPolynomial.aeval_bind₁, hf]
  obtain ⟨a, b, r, hab, heq, hr⟩ := hE.simple
  set ev : MvPolynomial (Fin G) dual_algebraic_closure_Q →+* ℂ := (MvPolynomial.aeval u).toRingHom with aeval_homogeneous_scaling_independence_valuation
  have h_deg : ∀ (x : Fin G → ℂ), (∀ i, w (x i) ≤ 1) → ∀ k,
      w (MvPolynomial.aeval x (Φ.coeff k)) ≤ 1 := fun x hx k =>
    mv_polynomial_eval_bound_polynomial_root_bounds w (fun d => hC _ (hE.rational_linear_map_integrality.2 k d).2) hx
  have h_psi_prop : (Φ.map ev).Monic := hE.monic.map _
  have h_psi_2 : ∀ k, w ((Φ.map ev).coeff k) ≤ 1 := fun k => by
    rw [coeff_map]; exact h_deg u w_u_le_one k
  have hyr : (Φ.map ev).IsRoot y := by rwa [IsRoot, eval_map]
  have hy1 : w y ≤ 1 := monic_root_bound w h_psi_prop h_psi_2 hyr
  refine ⟨lower l hE.leading, hy1, fun N τ h_16 hN hτ h_bool_weight nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat => ?_⟩
  by_contra kernel_nonzero
  set φ₀ := Φ.map (ring_hom_from_pq u₀) with hφ₀
  set h_val_order := φ₀.map (algebraMap dual_algebraic_closure_Q ℂ) with h_decomp_6
  have he₀ : ∀ P, algebraMap dual_algebraic_closure_Q ℂ (ring_hom_from_pq u₀ P) = MvPolynomial.aeval (fun i => (u₀ i : ℂ)) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [ring_hom_from_pq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]; simp [ring_hom_from_pq]
  have h_valuation_6 : h_val_order.Monic := (hE.monic.map _).map _
  have h_coeff_le_one : ∀ k, w (h_val_order.coeff k) ≤ 1 := fun k => by
    rw [coeff_map, coeff_map, he₀]; exact h_deg _ h_u0_le_u k
  have h_j_bound_4 : w (h_val_order.eval y) ≤ c ^ 2 := by
    have hlt : ∀ p : ℂ[X], p.natDegree ≤ Φ.natDegree → p.natDegree < Φ.natDegree + 1 := fun p hp =>
      Nat.lt_succ_of_le hp
    rw [← sub_zero (h_val_order.eval y), ← hyr.eq_zero,
      eval_eq_sum_range' (hlt _ (natDegree_map_le.trans natDegree_map_le)),
      eval_eq_sum_range' (hlt _ natDegree_map_le), ← Finset.sum_sub_distrib]
    refine w.map_sum_le fun k _ => ?_
    rw [← sub_mul, map_mul, map_pow, coeff_map, coeff_map, coeff_map, he₀]
    refine (mul_le_mul' (mv_polynomial_eval_difference_bound w (fun d => hC _ (hE.rational_linear_map_integrality.2 k d).2) h_u0_le_u w_u_le_one fun i => by
      rw [w.map_sub_swap]; exact hdiff i) (pow_le_one' hy1 k)).trans_eq (mul_one _)
  have hbc : ∀ (e : MvPolynomial (Fin G) dual_algebraic_closure_Q →+* ℂ) (x : Fin G → ℂ), (∀ i, w (x i) ≤ 1) →
      (∀ P, e P = MvPolynomial.aeval x P) → ∀ k, w ((b.map e).coeff k) ≤ 1 := fun e x hx hex k => by
    rw [coeff_map, hex]; exact mv_polynomial_eval_bound_polynomial_root_bounds w (fun d => hC _ ((hab k).2 d).2) hx
  have h_map_eq_6 : h_val_order = Φ.map ((algebraMap dual_algebraic_closure_Q ℂ).comp (ring_hom_from_pq u₀)) := by rw [h_decomp_6, hφ₀, Polynomial.map_map]
  have h_deriv_root_bound : ∀ β, h_val_order.IsRoot β → c ≤ w (h_val_order.derivative.eval β) := by
    intro β hβ
    have one_le_exp_beta := monic_root_bound w h_valuation_6 h_coeff_le_one hβ
    rw [h_map_eq_6] at hβ ⊢
    refine (log_height_division_bound _ hr).trans ?_
    rw [← complex_sign_to_zmod2, show algebraMap dual_algebraic_closure_Q ℂ (ring_hom_from_pq u₀ r) = ((algebraMap dual_algebraic_closure_Q ℂ).comp (ring_hom_from_pq u₀)) r from rfl,
      ← bezout_relation_evaluation heq _ hβ, map_mul]
    exact mul_le_of_le_one_left' (polynomial_eval_bound_polynomial_root_bounds w (hbc _ _ h_u0_le_u (fun P => he₀ P)) one_le_exp_beta)
  have roots_ne_zero_x : h_val_order.roots ≠ 0 := by
    intro h0
    have h1 : h_val_order = 1 := by rw [(IsAlgClosed.splits h_val_order).eq_prod_roots_of_monic h_valuation_6, h0]; simp
    have hd : Φ.natDegree = 0 := by
      rw [← hE.monic.natDegree_map ((algebraMap dual_algebraic_closure_Q ℂ).comp (ring_hom_from_pq u₀)), ← h_map_eq_6, h1, natDegree_one]
    have h2 : Φ.map ev = 1 := h_psi_prop.natDegree_eq_zero.1 (by rw [hE.monic.natDegree_map, hd])
    rw [IsRoot, h2, eval_one] at hyr
    exact one_ne_zero hyr
  obtain ⟨β, hβ, hy_applied⟩ := approximate_root_existence w h_valuation_6 hc0 roots_ne_zero_x h_deriv_root_bound h_j_bound_4
  obtain ⟨α, rfl⟩ : β ∈ (algebraMap dual_algebraic_closure_Q ℂ).range :=
    (IsAlgClosed.splits φ₀).mem_range_of_isRoot (hE.monic.map _).ne_zero hβ
  have hα : α ∈ L' := hroots α ((isRoot_map_iff (algebraMap dual_algebraic_closure_Q ℂ).injective).1 hβ)
  have h_tau_fixed_2 : τ (algebraMap dual_algebraic_closure_Q ℂ α) = algebraMap dual_algebraic_closure_Q ℂ α := hτ ⟨α, hα⟩
  have h_mem_norm : algebraMap dual_algebraic_closure_Q ℂ α ∈ N := hN ⟨α, hα⟩
  have hz : w ((y - algebraMap dual_algebraic_closure_Q ℂ α) / n) ≤ 1 := by
    rw [map_div₀, norm_sq_le_bound]; exact div_le_one_of_le₀ hy_applied hc0.le
  have h_nonvanish := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ (N.div_mem (N.sub_mem h_16 h_mem_norm) (natCast_mem N n)) hz
  have e : τ ((y - algebraMap dual_algebraic_closure_Q ℂ α) / n) - (y - algebraMap dual_algebraic_closure_Q ℂ α) / n = (τ y - y) / n := by
    rw [map_div₀, map_sub, h_tau_fixed_2, map_natCast]; ring
  rw [e, map_div₀, norm_sq_le_bound, div_lt_one hc0] at h_nonvanish
  have imag_part_lower_bound_2 : (Φ.map ev).IsRoot (τ y) := by
    have h : (Φ.map ev).eval (τ y) = τ ((Φ.map ev).eval y) := by
      rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, coeff_map, aeval_homogeneous_scaling_independence_valuation, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ring_equiv_fixes_aeval hτ h_bool_weight fun d => existence_n_tau (hE.rational_linear_map_integrality.2 k d).1]
    rw [IsRoot, h, hyr.eq_zero, map_zero]
  have f_t_bound := (derivative_root_separation_bound w h_psi_prop h_psi_2 hyr imag_part_lower_bound_2 kernel_nonzero).trans_lt
    ((w.map_sub_swap y (τ y)).trans_lt h_nonvanish)
  have h_vanishing_graded : c ≤ w ((Φ.map ev).derivative.eval y) := by
    refine (lower r hr).trans ?_
    rw [show MvPolynomial.aeval u r = ev r from rfl, ← bezout_relation_evaluation heq ev hyr, map_mul]
    exact mul_le_of_le_one_left' (polynomial_eval_bound_polynomial_root_bounds w (hbc _ _ w_u_le_one fun P => rfl) hy1)
  exact lt_irrefl _ (h_vanishing_graded.trans_lt f_t_bound)

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
