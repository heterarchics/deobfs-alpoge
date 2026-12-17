import Proofs.diophantine_approximation_data
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial hiding funext
open Module height_comparison_framework
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
noncomputable section
variable {K L τ : Type} [Field K] [Field L]

theorem weighted_homogeneous_approximation_germ_main.G_bind {P : MvPolynomial zero_counting_open_domain K} {e : ℕ × ℕ} (h : weighted_homogeneous_approximation_germ_main P e) {u : Fin 3 → MvPolynomial τ K}
    {v : Fin 2 → MvPolynomial τ K} {a b : ℕ} (hu : ∀ i, (u i).IsHomogeneous a) (ratio_le_sum_cross : ∀ i, (v i).IsHomogeneous b) :
    (bind₁ (Sum.elim u v) P).IsHomogeneous (e.1 * a + e.2 * b) := by
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have w := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro; exact zero_smul _ _)] at w
  have period_matrix_col0 : e.1 = ∑ i, d (.inl i) := by rw [← w]; simp [Fintype.sum_sum_type, Prod.fst_sum]
  have period_matrix_col1 : e.2 = ∑ i, d (.inr i) := by rw [← w]; simp [Fintype.sum_sum_type, Prod.snd_sum]
  show (aeval (Sum.elim u v) (monomial d (P.coeff d))).IsHomogeneous _
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by intro; exact pow_zero _), Fintype.prod_sum_type, period_matrix_col0, period_matrix_col1, Finset.sum_mul,
    Finset.sum_mul]
  exact ((IsHomogeneous.prod _ (fun i => u i ^ d (.inl i)) _ fun i _ => mul_comm a _ ▸ (hu i).pow _).mul
    (IsHomogeneous.prod _ (fun i => v i ^ d (.inr i)) _ fun i _ => mul_comm b _ ▸ (ratio_le_sum_cross i).pow _)).C_mul _
theorem weighted_homogeneous_approximation_germ_main.map {P : MvPolynomial zero_counting_open_domain K} {e : ℕ × ℕ} (h : weighted_homogeneous_approximation_germ_main P e) (s : K →+* L) : weighted_homogeneous_approximation_germ_main (map s P) e :=
  fun _ a => h fun z => a (by rw [coeff_map, z, map_zero])
theorem eval_bind1_sum_elim (u : Fin 3 → MvPolynomial τ K) (v : Fin 2 → MvPolynomial τ K) (P : MvPolynomial zero_counting_open_domain K) (x : τ → K) :
    eval x (bind₁ (Sum.elim u v) P) = eval (Sum.elim (fun i => eval x (u i)) fun i => eval x (v i)) P :=
  (eval_bind_one_eq_ev_compose _ _ _).trans (congrArg (fun z : zero_counting_open_domain → K => eval z P) (funext fun i => by cases i <;> rfl))
theorem weighted_homogeneous_approximation_germ_main.smul {P : MvPolynomial zero_counting_open_domain K} {e : ℕ × ℕ} (h : weighted_homogeneous_approximation_germ_main P e) (c : K) (y : Fin 3 → K) (s : Fin 2 → K) :
    eval (Sum.elim (c • y) s) P = c ^ e.1 * eval (Sum.elim y s) P := by
  have := eval_smul_homogeneous_height_chain_conjectures (h.G_bind (isHomogeneous_X K) fun i => isHomogeneous_C _ (s i)) c y
  simpa only [eval_bind1_sum_elim, eval_X, eval_C, mul_one, mul_zero, add_zero] using this
theorem ring_hom_commutes_smul (s : K →+* L) (c : K) (v : τ → K) : s ∘ (c • v) = s c • s ∘ v := funext fun _ => map_mul s _ _
theorem iterate_map_ring_hom {N e : ℕ} (g : homogeneous_injective_system K N e) (s : K →+* L) (n : ℕ) (v : finsupp_zmod_p K N) :
    (g.map s).H_det_one^[n] (s ∘ v) = s ∘ g.H_det_one^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, homogeneous_injective_system.matrix_apply_map_commute]
theorem nonzero_vector_scalar_multiple {v : Fin 2 → K} (h : v ≠ 0) : ∃ x, ∃ c : K, c ≠ 0 ∧ v = c • option_to_vector x := by
  by_cases e : v 1 = 0
  · exact ⟨none, v 0, fun z => h (funext (Fin.forall_fin_two.2 ⟨z, e⟩)),
      funext (Fin.forall_fin_two.2 ⟨(mul_one _).symm, e.trans (mul_zero _).symm⟩)⟩
  · exact ⟨some (v 0 / v 1), v 1, e, funext (Fin.forall_fin_two.2 ⟨(mul_div_cancel₀ _ e).symm, (mul_one _).symm⟩)⟩
theorem finite_zero_set_homogeneous [Infinite L] (s : K →+* L) {G : MvPolynomial (Fin 2) L} {e : ℕ} (h : G.IsHomogeneous e) (germ_at_zero : G ≠ 0) :
    {x : Option K | eval (s ∘ option_to_vector x) G = 0}.Finite := by
  have hp : ∀ a : L, (aeval ![Polynomial.X, 1] G : Polynomial L).eval a = eval ![a, 1] G := fun a =>
    (congrFun (Polynomial.coe_aeval_eq_eval a) _).symm.trans ((comp_aeval_apply _ (Polynomial.aeval a) G).trans
      (congrArg (fun z : Fin 2 → L => eval z G) (funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩))))
  have p0 : (aeval ![Polynomial.X, 1] G : Polynomial L) ≠ 0 := fun z =>
    mul_ne_zero germ_at_zero (X_ne_zero 1) (MvPolynomial.funext fun t => by
      rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
      intro n
      rw [show t = t 1 • ![t 0 / t 1, 1] from
        funext (Fin.forall_fin_two.2 ⟨(mul_div_cancel₀ _ n).symm, (mul_one _).symm⟩), eval_smul_homogeneous_height_chain_conjectures h, ← hp, z,
        Polynomial.eval_zero, mul_zero])
  refine ((((Polynomial.finite_setOf_isRoot p0).preimage s.injective.injOn).image some).insert none).subset ?_
  rintro (_ | a) q
  · exact .inl rfl
  · refine .inr ⟨a, (hp _).trans (Eq.trans ?_ q), rfl⟩
    exact congrArg (fun z : Fin 2 → L => eval z G) (funext (Fin.forall_fin_two.2 ⟨rfl, (map_one s).symm⟩))
theorem iterate_scalar_periodicity {N e : ℕ} (F : homogeneous_injective_system L N e) {y : finsupp_zmod_p L N} {m p : ℕ} {c : L} (h : F.H_det_one^[m + p] y = c • F.H_det_one^[m] y)
    (i k : ℕ) : ∃ c' : L, F.H_det_one^[m + i + k * p] y = c' • F.H_det_one^[m + i] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨c', ih⟩ := ih
    refine ⟨c ^ e ^ (i + k * p) * c', ?_⟩
    rw [show m + i + (k + 1) * p = i + k * p + (m + p) by ring, Function.iterate_add_apply F.H_det_one (i + k * p), h,
      ← F.iterate_morphism_eval (i + k * p), homogeneous_injective_system.eval_pair_smul, F.iterate_morphism_eval, ← Function.iterate_add_apply F.H_det_one (i + k * p),
      show i + k * p + m = m + i + k * p by ring, ih, smul_smul]
theorem descend_linear_relation_approximation_germ_main {I : Type} (s : K →+* L) (a : I → Fin 2 → K) {c : Fin 2 → L} (c0 : c ≠ 0) {Y : Set I}
    (h : ∀ z ∈ Y, ∑ i, c i * s (a z i) = 0) : ∃ c : Fin 2 → K, c ≠ 0 ∧ ∀ z ∈ Y, ∑ i, c i * a z i = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 c0
  obtain ⟨φ, -, a1, a2, -⟩ := transfer_to_smaller_field (σ := Unit) s hi
  exact ⟨fun i => φ (c i), fun z => a1 (congrFun z i), fun z hz => by
    simpa only [map_sum, a2, map_zero] using congrArg φ (h z hz)⟩
theorem eventual_dominance_exponential (b B c k e e' : ℕ) : ∃ n₀, ∀ n, n₀ ≤ n → ∀ d D m r t : ℕ, 1 ≤ d → 1 ≤ D → m ≤ D → r ≤ c * d →
    t ≤ B * r ^ k + 1 → b * m + t * (e * m + e') ≤ n * (d * D) ^ n := by
  refine ⟨b + (B * c ^ k + 1) * (e + e') + (k + 1), fun n hn d D m r t d1 D1 hm hr ht => ?_⟩
  have a1 : d ≤ d * D := Nat.le_mul_of_pos_right _ D1
  have a2 : m ≤ d * D := hm.trans (Nat.le_mul_of_pos_left _ d1)
  generalize d * D = W at a1 a2
  have w : 1 ≤ W := d1.trans a1
  have a3 : 1 ≤ W ^ k := Nat.one_le_pow _ _ w
  have a_le_t_minus_invR_times_J_with_Q : t ≤ B * (c * W) ^ k + W ^ k := ht.trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hr.trans (Nat.mul_le_mul_left _ a1)) _)) a3)
  calc _ ≤ b * (W ^ k * W) + (B * (c * W) ^ k + W ^ k) * (e * W + e' * W) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (a2.trans (Nat.le_mul_of_pos_left _ a3)))
          (Nat.mul_le_mul a_le_t_minus_invR_times_J_with_Q (Nat.add_le_add (Nat.mul_le_mul_left _ a2) (Nat.le_mul_of_pos_right _ w)))
    _ = (b + (B * c ^ k + 1) * (e + e')) * W ^ (k + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right w (by omega))

variable [Algebra K L] {f : E291425.homogeneous_injective_system K 2} {l : ℕ} {ψ : E291425.homogeneous_injective_system K 1} {R : Finset (MvPolynomial zero_counting_open_domain K)}
theorem vanishes_on_ideal_comp_injective {y : Fin 3 → K} {s : Fin 2 → K} :
    isometry_structure R (fun i => algebraMap K L (y i)) (fun i => algebraMap K L (s i)) ↔ isometry_structure R y s := forall₂_congr fun P _ => by
  rw [show Sum.elim (fun i => algebraMap K L (y i)) (fun i => algebraMap K L (s i)) =
    algebraMap K L ∘ Sum.elim y s from funext fun i => by cases i <;> rfl, aeval_algebraMap_apply,
    map_eq_zero]
theorem aeval_bind1_rename (F : E291425.homogeneous_injective_system K 2) (v : Fin 2 → MvPolynomial zero_counting_open_domain K) (P : MvPolynomial zero_counting_open_domain K) (z : zero_counting_open_domain → L) :
    aeval z (bind₁ (Sum.elim (fun i => rename Sum.inl (F.F i)) v) P) =
      aeval (Sum.elim (F.primrec_fst_of_tuple (z ∘ .inl)) fun i => aeval z (v i)) P :=
  (aeval_bind₁ _ _ _).trans (congrArg (fun x : zero_counting_open_domain → L => aeval x P) (funext fun i => by
    cases i
    exacts [aeval_rename _ _ _, rfl]))
variable [IsAlgClosed K]
theorem forward_invariant_set_structure.pow_preserves_relation_forward (h : forward_invariant_set_structure f l ψ R) (y : Fin 3 → L) (s : Fin 2 → L) (z : isometry_structure R y s) :
    isometry_structure R ((f.pow l).primrec_fst_of_tuple y) (ψ.primrec_fst_of_tuple s) := fun P hP => by
  have := transfer (Z := {G | G ∈ R}) (H := bind₁ (Sum.elim (fun i => rename Sum.inl ((f.pow l).F i))
    fun i => rename Sum.inr (ψ.F i)) P) (fun z q => (aeval_bind1_rename _ _ P z).trans (by
      simp only [aeval_rename]
      exact h.fwd _ _ (fun G g => by rw [Sum.elim_comp_inl_inr]; exact q G g) P hP)) (Sum.elim y s) fun G g => z G g
  rw [aeval_bind1_rename] at this
  simp only [aeval_rename] at this
  exact this
theorem forward_invariant_set_structure.base' (h : forward_invariant_set_structure f l ψ R) (y : Fin 3 → L) (s : Fin 2 → L) (z : ∀ s, isometry_structure R ((f.pow l).primrec_fst_of_tuple y) s) : isometry_structure R y s :=
  fun P hP => transfer (Z := {H | ∃ G ∈ R, ∃ s : Fin 2 → K,
      H = bind₁ (Sum.elim (fun i => rename Sum.inl ((f.pow l).F i)) fun i => C (s i)) G}) (fun z q => by
    have := h.base (z ∘ .inl) (fun s G g => by
      have := (aeval_bind1_rename _ _ G z).symm.trans (q _ ⟨G, g, s, rfl⟩)
      simp only [aeval_C] at this
      exact this) (z ∘ .inr) P hP
    rwa [Sum.elim_comp_inl_inr] at this) _ (by
      rintro _ ⟨G, g, s', rfl⟩
      exact (aeval_bind1_rename _ _ G _).trans (z _ G g))

end
end height_chain_conjectures.approximation_germ_main
