import Proofs.substitution_height_bound
import Proofs.matrix_weighted_intertwining

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.efficient_domain_existence
open Matrix Finset bilinear_form_shift_operator.N MvPolynomial

theorem exists_root_extending_independent_tuple (q C : ℤ) {k : ℕ} (hk : k ≠ 0) :
    ∃ r : ℤ, r ∣ q ∧ q ∣ C * r ^ k ∧ ∀ t, q ∣ C * t ^ k → r ∣ t := by
  let I : Ideal ℤ :=
    { carrier := {t | q ∣ C * t ^ k}
      add_mem' := fun {a b} ha hb => by
        obtain ⟨g, a', b', hab, rfl, rfl⟩ : ∃ g a' b' : ℤ, IsCoprime a' b' ∧ a = g * a' ∧ b = g * b' := by
          obtain ⟨a', b', h1, h2, h3⟩ := extract_gcd a b
          exact ⟨_, a', b', (gcd_isUnit_iff _ _).1 h3, h1, h2⟩
        obtain ⟨x, y, e⟩ := hab.pow (m := k) (n := k)
        have : q ∣ C * g ^ k := by
          convert dvd_add (Dvd.dvd.mul_left ha x) (Dvd.dvd.mul_left hb y) using 1
          rw [mul_pow, mul_pow]; linear_combination -C * g ^ k * e
        show q ∣ _
        rw [← mul_add, mul_pow, ← mul_assoc]; exact this.mul_right _
      zero_mem' := by simp [hk]
      smul_mem' := fun c a ha => by
        show q ∣ _
        rw [smul_eq_mul, mul_pow, mul_left_comm]; exact Dvd.dvd.mul_left ha _ }
  refine ⟨Submodule.IsPrincipal.generator I, (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 ?_,
    Submodule.IsPrincipal.generator_mem I, fun t ht => (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 ht⟩
  exact (dvd_pow_self q hk).mul_left C

section Size
variable {σ : Type} {N : ℕ}

def poly_size_bound (N k : ℕ) (p : MvPolynomial σ ℤ) : Prop := poly_bound_inductive k ((N + 4) ^ k) p

theorem poly_size_bound.mono {a b : ℕ} {p : MvPolynomial σ ℤ} (h : poly_size_bound N a p) (hab : a ≤ b) : poly_size_bound N b p :=
  poly_bound_inductive.mono h hab (Nat.pow_le_pow_right (by omega) hab)
theorem poly_size_bound.X (i : σ) : poly_size_bound N 1 (X i) := (poly_bound_inductive.X i).mono le_rfl (by rw [pow_one]; omega)
theorem poly_size_bound.one_2 : poly_size_bound N 0 (1 : MvPolynomial σ ℤ) := poly_bound_inductive.one_2
theorem poly_size_bound.mul {a b : ℕ} {p q : MvPolynomial σ ℤ} (hp : poly_size_bound N a p) (hq : poly_size_bound N b q) : poly_size_bound N (a + b) (p * q) :=
  (poly_bound_inductive.mul hp hq).mono le_rfl (pow_add _ _ _).ge
theorem poly_size_bound.sub_2 {a : ℕ} {p q : MvPolynomial σ ℤ} (hp : poly_size_bound N a p) (hq : poly_size_bound N a q) : poly_size_bound N (a + 1) (p - q) :=
  (poly_bound_inductive.sub_2 hp hq).mono (by omega) (by rw [pow_succ]; nlinarith [Nat.zero_le ((N + 4) ^ a)])
theorem poly_size_bound.G_sum {ι : Type} [Fintype ι] {a j : ℕ} {p : ι → MvPolynomial σ ℤ} (hj : Fintype.card ι ≤ N ^ j)
    (h : ∀ i, poly_size_bound N a (p i)) : poly_size_bound N (a + j) (∑ i, p i) :=
  (poly_bound_inductive.G_sum univ fun i _ => h i).mono (by omega) (by
    rw [sum_const, smul_eq_mul, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (hj.trans (Nat.pow_le_pow_left (by omega) _)))
theorem poly_size_bound.small {k : ℕ} {p : MvPolynomial σ ℤ} (h : poly_size_bound N k p) (hk : k ≤ 2 * N + 9) :
    poly_bound_inductive ((N + 4) * (2 * N + 9)) (2 ^ ((N + 4) * (2 * N + 9))) p :=
  poly_bound_inductive.mono (h.mono hk) (Nat.le_mul_of_pos_left _ (by omega))
    (by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

variable {n : Type} [Fintype n] [DecidableEq n] {a b : ℕ} {P Q : Matrix n n (MvPolynomial σ ℤ)}

def matrix_entry_size_bound (k : ℕ) (P : Matrix n n (MvPolynomial σ ℤ)) : Prop := ∀ i j, poly_size_bound (Fintype.card n) k (P i j)

omit [DecidableEq n] in
theorem matrix_entry_size_bound.mul (hP : matrix_entry_size_bound a P) (hQ : matrix_entry_size_bound b Q) : matrix_entry_size_bound (a + b + 1) (P * Q) := fun i j =>
  poly_size_bound.G_sum (pow_one _).ge fun k => (hP i k).mul (hQ k j)
omit [DecidableEq n] in
theorem matrix_entry_size_bound.sub_2 (hP : matrix_entry_size_bound a P) (hQ : matrix_entry_size_bound a Q) : matrix_entry_size_bound (a + 1) (P - Q) := fun i j => (hP i j).sub_2 (hQ i j)
omit [DecidableEq n] in
theorem matrix_entry_size_bound.trace (hP : matrix_entry_size_bound a P) : poly_size_bound (Fintype.card n) (a + 1) P.trace := poly_size_bound.G_sum (pow_one _).ge fun k => hP k k
theorem matrix_entry_size_bound.holds_operator_norm_indicator_properties {e : n × n → Matrix n n (MvPolynomial σ ℤ)} (he : ∀ p, matrix_entry_size_bound 1 (e p)) (hP : matrix_entry_size_bound a P) :
    matrix_entry_size_bound (a + 4) (P - Sub_prod e P) := fun i j => by
  refine ((hP i j).mono (by omega : a ≤ a + 1 + 2)).sub_2 ?_
  rw [Sub_prod, Matrix.sum_apply]
  exact poly_size_bound.G_sum (by simp [sq]) fun p => (hP p.1 p.2).mul (he p i j)
theorem matrix_entry_size_bound.pow (hP : matrix_entry_size_bound 1 P) (k : ℕ) : matrix_entry_size_bound (2 * k) (P ^ k) := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    exacts [poly_size_bound.one_2, poly_bound_inductive.zero_2 _ _]
  | succ k ih => rw [pow_succ]; exact ih.mul hP
theorem matrix_entry_size_bound.det (hP : matrix_entry_size_bound 1 P) : poly_size_bound (Fintype.card n) (2 * Fintype.card n) P.det :=
  (poly_bound_inductive.det hP).mono (by omega) (by
    rw [pow_one, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))

end Size

variable {n : Type} [Fintype n] [DecidableEq n]

def ceil_t_pow (N : ℕ) : ℕ := mollified_bound ((N * N + (N * N + 3)) * (N * N) + 1) ((N + 4) * (2 * N + 9))

theorem spec {e b : n × n → Matrix n n ℤ} {u x a : Matrix n n ℤ} {q : ℤ} (hu : IsCoprime u.det q)
    (hl : ∀ p p', e p * e p' - e p' * e p = Sub_prod e (e p * e p' - e p' * e p)) (hb : ∀ p, b p = Sub_prod e (b p))
    (hn : ∀ p i j, q ∣ (u * e p - b p * u) i j) (hx : x = Sub_prod e x) (ha : a = Sub_prod e a) :
    ((∀ p, q ∣ (e p * x).trace) →
      q ∣ (2 ^ ceil_t_pow (Fintype.card n)).factorial * (u * (a * x - x * a)).trace ^ ceil_t_pow (Fintype.card n)) ∧
    ((∀ p i j, q ∣ (e p * x - x * e p) i j) → (∀ i j, q ∣ (x ^ Fintype.card n) i j) →
      q ∣ (2 ^ ceil_t_pow (Fintype.card n)).factorial * (u * x).trace ^ ceil_t_pow (Fintype.card n)) := by
  obtain ⟨v, v', ratio_le_sum_cross⟩ := hu
  let μ := (n × n) ⊕ (n × n) ⊕ Fin 3
  let σ := Option (μ × n × n)
  let D : μ → Matrix n n ℤ := Sum.elim e (Sum.elim b ![u, x, a])
  let V : μ → Matrix n n (MvPolynomial σ ℤ) := fun k => of fun i j => X (some (k, i, j))
  have hV : ∀ k, matrix_entry_size_bound 1 (V k) := fun k i j => poly_size_bound.X _
  let pt : σ → ℤ := fun o => o.elim v fun p => D p.1 p.2.1 p.2.2
  let φ : MvPolynomial σ ℤ →+* ℤ := (aeval pt).toRingHom
  have hφ : ∀ k, φ.mapMatrix (V k) = D k := fun k => Matrix.ext fun i j => aeval_X pt _
  have tr : ∀ {A : Type} [CommRing A] (ψ : MvPolynomial σ ℤ →+* A) (P : Matrix n n (MvPolynomial σ ℤ)),
      ψ P.trace = (ψ.mapMatrix P).trace := fun ψ P => by simp [Matrix.trace]
  have main : ∀ f k, poly_size_bound (Fintype.card n) k f → k ≤ 2 * Fintype.card n + 9 →
      (∀ (ψ : MvPolynomial σ ℤ →+* ℂ) (N : Submodule ℂ (Matrix n n ℂ)),
        (∀ E k, poly_size_bound (Fintype.card n) k E → k ≤ 2 * Fintype.card n + 9 → q ∣ φ E → ψ E = 0) →
        (∀ P k, matrix_entry_size_bound k P → k ≤ 2 * Fintype.card n + 9 → (∀ i j, q ∣ φ.mapMatrix P i j) → ψ.mapMatrix P = 0) →
        (∀ w ∈ N, w ∈ Submodule.span ℂ (Set.range fun p => ψ.mapMatrix (V (.inl p)))) →
        (∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) → IsUnit (ψ.mapMatrix (V (.inr (.inr 0)))).det →
        (∀ a ∈ N, ∃ b ∈ N, ψ.mapMatrix (V (.inr (.inr 0))) * a = b * ψ.mapMatrix (V (.inr (.inr 0)))) →
        ψ.mapMatrix (V (.inr (.inr 1))) ∈ N → ψ.mapMatrix (V (.inr (.inr 2))) ∈ N → ψ f = 0) →
      q ∣ (2 ^ ceil_t_pow (Fintype.card n)).factorial * φ f ^ ceil_t_pow (Fintype.card n) := fun f k hf hk H => by
    obtain ⟨c, c0, c1, c2⟩ := integer_nullstellensatz_bound _ {E | poly_bound_inductive _ _ E ∧ q ∣ φ E} f (fun E hE => hE.1) (hf.small hk) fun z hz => by
      let ψ : MvPolynomial σ ℤ →+* ℂ := (aeval z).toRingHom
      have t1 : ∀ E k, poly_size_bound (Fintype.card n) k E → k ≤ 2 * Fintype.card n + 9 → q ∣ φ E → ψ E = 0 :=
        fun E k h1 h2 h3 => hz E ⟨h1.small h2, h3⟩
      have t2 : ∀ P k, matrix_entry_size_bound k P → k ≤ 2 * Fintype.card n + 9 → (∀ i j, q ∣ φ.mapMatrix P i j) → ψ.mapMatrix P = 0 :=
        fun P k h1 h2 h3 => Matrix.ext fun i j => t1 _ k (h1 i j) h2 (h3 i j)
      have bound_on_bind_one_pow_height_bound_parameters : ∀ P k, matrix_entry_size_bound k P → k ≤ 4 → φ.mapMatrix P = Sub_prod e (φ.mapMatrix P) →
          ψ.mapMatrix P ∈ stabilizer_of_fixed_point fun p => ψ.mapMatrix (V (.inl p)) := fun P k h1 h2 h3 => by
        have := t2 _ _ (matrix_entry_size_bound.holds_operator_norm_indicator_properties (fun p => hV (.inl p)) h1) (by omega) fun i j => by
          rw [map_sub, pi_map_fst_eq, show (fun p => φ.mapMatrix (V (.inl p))) = e from funext fun p => hφ _, ← h3, sub_self]
          exact dvd_zero q
        rwa [map_sub, pi_map_fst_eq, sub_eq_zero] at this
      refine H ψ _ t1 t2 (fun w => fixed_point_in_span) (fun a ha b hb => commutator_span_extension_integer_matrix_congruence ?_ (fixed_point_in_span ha) (fixed_point_in_span hb)) ?_
        (fun a ha => intertwining_extends_to_span _ ?_ (fixed_point_in_span ha)) (bound_on_bind_one_pow_height_bound_parameters _ 1 (hV _) (by omega) (by rw [hφ]; exact hx))
        (bound_on_bind_one_pow_height_bound_parameters _ 1 (hV _) (by omega) (by rw [hφ]; exact ha))
      · rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
        simpa only [map_sub, map_mul] using bound_on_bind_one_pow_height_bound_parameters _ _ (((hV (.inl p)).mul (hV (.inl p'))).sub_2 ((hV (.inl p')).mul
          (hV (.inl p)))) le_rfl (by simp only [map_sub, map_mul, hφ]; exact hl p p')
      · have := t1 _ _ (((poly_size_bound.X none).mul (hV (.inr (.inr 0))).det).sub_2 (poly_size_bound.one_2.mono (Nat.zero_le _))) (by omega)
          ⟨-v', by
            rw [map_sub, map_mul, map_one, RingHom.map_det, hφ, show φ (X none) = v from aeval_X pt _]
            change v * u.det - 1 = _
            linear_combination ratio_le_sum_cross⟩
        rw [map_sub, map_mul, map_one, RingHom.map_det, sub_eq_zero] at this
        exact IsUnit.of_mul_eq_one_right _ this
      · rintro _ ⟨p, rfl⟩
        refine ⟨_, bound_on_bind_one_pow_height_bound_parameters _ 1 (hV (.inr (.inl p))) (by omega) (by rw [hφ]; exact hb p), ?_⟩
        have := t2 _ _ (((hV (.inr (.inr 0))).mul (hV (.inl p))).sub_2 ((hV (.inr (.inl p))).mul
          (hV (.inr (.inr 0))))) (by omega) (by simp only [map_sub, map_mul, hφ]; exact hn p)
        rwa [map_sub, map_mul, map_mul, sub_eq_zero] at this
    have hc : mollified_bound (Fintype.card σ) ((Fintype.card n + 4) * (2 * Fintype.card n + 9)) = ceil_t_pow (Fintype.card n) := by
      simp [ceil_t_pow, σ, μ]
    rw [hc] at c1 c2
    exact (c2 pt q fun E hE => hE.2).trans (mul_dvd_mul_right
      (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 c0) c1))) _)
  constructor
  · intro h
    have := main _ _ ((hV (.inr (.inr 0))).mul (((hV (.inr (.inr 2))).mul (hV (.inr (.inr 1)))).sub_2
      ((hV (.inr (.inr 1))).mul (hV (.inr (.inr 2)))))).trace (by omega) fun ψ N t1 _ sp lie u0 u1 hx' ha' => by
        simp only [tr, map_sub, map_mul]
        refine trace_zero_commutator_invariant lie u0 u1 ha' hx' fun w hw => trace_zero_on_span ?_ (sp w hw)
        rintro _ ⟨p, rfl⟩
        simpa only [tr, map_mul] using t1 _ _ ((hV (.inl p)).mul (hV (.inr (.inr 1)))).trace (by omega)
          (by simp only [tr, map_mul, hφ]; exact h p)
    simp only [tr, map_sub, map_mul, hφ] at this
    exact this
  · intro h h'
    have := main _ _ ((hV (.inr (.inr 0))).mul (hV (.inr (.inr 1)))).trace (by omega)
      fun ψ N _ t2 sp _ u0 u1 hx' _ => by
        simp only [tr, map_mul]
        refine fourier_coefficient u0 u1 hx' (fun w hw => sub_eq_zero.1 (commutator_span_extension_integer_matrix_congruence (W := ⊥) ?_ (sp w hw)
          (Submodule.mem_span_singleton_self _))) ⟨Fintype.card n, ?_⟩
        · rintro _ ⟨p, rfl⟩ _ rfl
          simpa only [map_sub, map_mul, Submodule.mem_bot] using t2 _ _ (((hV (.inl p)).mul (hV (.inr (.inr 1)))).sub_2
            ((hV (.inr (.inr 1))).mul (hV (.inl p)))) (by omega) (by simp only [map_sub, map_mul, hφ]; exact h p)
        · rw [← map_pow]
          exact t2 _ _ ((hV (.inr (.inr 1))).pow _) (by omega) (by simp only [map_pow, hφ]; exact h')
    simp only [tr, map_mul, hφ] at this
    exact this

def ceil_t_pow_bound_function (N : ℕ) : ℕ := 2 ^ ceil_t_pow N + N + (ceil_t_pow N + 2) ^ 2

theorem subset_lemma {W : Submodule ℚ (Matrix n n ℚ)} {U δ q} (h : valid_induction_hypothesis W U δ q) (q0 : q ≠ 0) {x} (hx : int_to_rat_coe x ∈ W)
    (ht : ∀ w, int_to_rat_coe w ∈ W → q ∣ (w * x).trace) : ∃ r, r ∣ q ∧ (∀ i j, r ∣ x i j) ∧
      (IsUnit r → q ∣ ((ceil_t_pow_bound_function (Fintype.card n)).factorial * δ) ^ ceil_t_pow_bound_function (Fintype.card n)) := by
  obtain ⟨e, e1, e2, phi_preserves_sum_condition⟩ := extend_derivations_to_adjoin W
  have single_element : ∀ a b, int_to_rat_coe a ∈ W → int_to_rat_coe b ∈ W → int_to_rat_coe (a * b - b * a) ∈ W := fun a b ha hb => by
    rw [map_sub, map_mul, map_mul]; exact h.lie _ ha _ hb
  choose b box_power box_scalar_multiple using fun u hu p => h.nilpotent_ideal_membership u hu _ (e1 p)
  have sp := fun r (hr : r ∣ q) u (hu : u ∈ U) a (ha : int_to_rat_coe a ∈ W) =>
    spec (e := e) (x := x) (a := a) ((h.unit u hu).of_isCoprime_of_dvd_right hr)
      (fun p p' => e2 _ (single_element _ _ (e1 p) (e1 p'))) (fun p => e2 _ (box_power u hu p)) (fun p i j => hr.trans (box_scalar_multiple u hu p i j))
      (e2 x hx) (e2 a ha)
  clear box_power box_scalar_multiple
  have hK : ceil_t_pow (Fintype.card n) ≠ 0 := Nat.succ_ne_zero _
  have c1 : 2 ^ ceil_t_pow (Fintype.card n) ≤ ceil_t_pow_bound_function (Fintype.card n) := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have c2 : Fintype.card n ≤ ceil_t_pow_bound_function (Fintype.card n) := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have matrix_divisibility_implies_subspace_preservation : (ceil_t_pow (Fintype.card n) + 2) ^ 2 ≤ ceil_t_pow_bound_function (Fintype.card n) := Nat.le_add_left _ _
  have d1 := Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial c1)
  have d2 := Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial c2)
  generalize ceil_t_pow (Fintype.card n) = K at *
  generalize ceil_t_pow_bound_function (Fintype.card n) = c at *
  obtain ⟨field_extension_valuation_closure, a1, a2, a3⟩ := exists_root_extending_independent_tuple q (2 ^ K).factorial hK
  obtain ⟨existence_of_t_and_pi, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := exists_root_extending_independent_tuple field_extension_valuation_closure δ one_ne_zero
  obtain ⟨ev_negation_identity, f1, f2, pair_three_eq_not⟩ := exists_root_extending_independent_tuple existence_of_t_and_pi (Fintype.card n).factorial one_ne_zero
  obtain ⟨existence_of_z_v_t_pi, g1, g2, eta2_over_eta3_cubed⟩ := exists_root_extending_independent_tuple ev_negation_identity (2 ^ K).factorial hK
  obtain ⟨field_extension_rational_function_closure, nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ := exists_root_extending_independent_tuple existence_of_z_v_t_pi δ one_ne_zero
  simp only [pow_one] at box_scalar_multiple card_le_two_pow_threshold f2 pair_three_eq_not pair_two_eq_add pair_three_eq_mul
  have s1 : ∀ p i j, existence_of_t_and_pi ∣ (e p * x - x * e p) i j := fun p i j => card_le_two_pow_threshold _ (h.sep field_extension_valuation_closure a1 _ (single_element _ _ (e1 p) hx)
    (fun u hu => a3 _ ((sp q dvd_rfl u hu _ (e1 p)).1 fun p => ht _ (e1 p))) i j)
  obtain ⟨m, cc, m0, hm⟩ := h.single_element phi_preserves_sum_condition hx
  have h3 : ev_negation_identity ∣ q := f1.trans (box_power.trans a1)
  have s2 : ∀ i j, ev_negation_identity ∣ (x ^ Fintype.card n) i j := fun i j => pair_three_eq_not _ (divisibility_factorial_nilpotent_power (fun p => e2 _ (e1 p))
    (ne_zero_of_dvd_ne_zero q0 (box_power.trans a1)) (fun p => e2 _ (single_element _ _ hx (e1 p))) s1 m0 hm i j)
  refine ⟨field_extension_rational_function_closure, nat_index_eq.trans (g1.trans h3), fun i j => pair_three_eq_mul _ (h.sep existence_of_z_v_t_pi (g1.trans h3) x hx (fun u hu => eta2_over_eta3_cubed _
    ((sp ev_negation_identity h3 u hu x hx).2 (fun p i j => f1.trans (s1 p i j)) s2)) i j), fun hu => ?_⟩
  have symplectic_action_implies_matrix_en : existence_of_z_v_t_pi ∣ δ := (hu.dvd_mul_right).1 pair_two_eq_add
  have bound_on_bind_one_pow_height_bound_parameters : ev_negation_identity ∣ c.factorial * δ ^ K := g2.trans (mul_dvd_mul d1 (pow_dvd_pow_of_dvd symplectic_action_implies_matrix_en _))
  have t1 : field_extension_valuation_closure ∣ δ * (c.factorial * (c.factorial * δ ^ K)) := box_scalar_multiple.trans (mul_dvd_mul_left _ (f2.trans (mul_dvd_mul d2 bound_on_bind_one_pow_height_bound_parameters)))
  refine (a2.trans (mul_dvd_mul d1 (pow_dvd_pow_of_dvd t1 _))).trans ?_
  rw [show (c.factorial : ℤ) * (δ * (c.factorial * (c.factorial * δ ^ K))) ^ K =
    (c.factorial : ℤ) ^ (2 * K + 1) * δ ^ (K * K + K) by ring, mul_pow]
  exact mul_dvd_mul (pow_dvd_pow _ (by nlinarith)) (pow_dvd_pow _ (by nlinarith))

theorem from_avg (W : Submodule ℚ (Matrix n n ℚ)) (δ : ℤ) (k : ℕ) : ∀ U q x, q.natAbs = k → valid_induction_hypothesis W U δ q → q ≠ 0 →
    int_to_rat_coe x ∈ W → (∀ w, int_to_rat_coe w ∈ W → q ∣ (w * x).trace) →
    ∀ i j, q ∣ ((ceil_t_pow_bound_function (Fintype.card n)).factorial * δ) ^ ceil_t_pow_bound_function (Fintype.card n) * x i j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U q x hk h q0 hx ht i j
    obtain ⟨r, ⟨q', rfl⟩, r2, real_inequality_convexity⟩ := subset_lemma h q0 hx ht
    by_cases hr : IsUnit r
    · exact (real_inequality_convexity hr).mul_right _
    choose y hy using r2
    obtain rfl : x = r • of y := Matrix.ext hy
    have poly_f : r ≠ 0 := left_ne_zero_of_mul q0
    have poly_factor : q' ≠ 0 := right_ne_zero_of_mul q0
    have lt : q'.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have := mt Int.isUnit_iff_natAbs_eq.2 hr
      have := Int.natAbs_pos.2 poly_f
      have := Int.natAbs_pos.2 poly_factor
      nlinarith [show 2 ≤ r.natAbs by omega]
    have := ih _ lt _ q' (of y) rfl (h.mono (dvd_mul_left q' r)) poly_factor
      (by rwa [int_matrix_to_rat_matrix_smul, Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 poly_f)] at hx)
      (fun w hw => by
        have := ht w hw
        rwa [mul_smul_comm, trace_smul, smul_eq_mul, mul_dvd_mul_iff_left poly_f] at this) i j
    rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_dvd_mul_left r this

end approximation_growth_bounds.efficient_domain_existence
