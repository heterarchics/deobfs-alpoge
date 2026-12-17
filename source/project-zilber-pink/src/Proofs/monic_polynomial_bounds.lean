import Proofs.separation_degree_bound
import Proofs.iterated_derivative_taylor

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
open MvPolynomial hiding funext
open Metric
variable {κ ι : Type} [Fintype κ] [Fintype ι] {k w : ℕ}

theorem uniform_bound_on_unit_ball (B : ι → MvPolynomial κ ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : κ → ℂ, ‖u‖ ≤ 1 → ‖fun i => eval u (B i)‖ ≤ C :=
  ((isCompact_closedBall (0 : κ → ℂ) 1).exists_bound_of_continuousOn (continuous_pi fun i =>
    continuous_eval (B i)).continuousOn).imp fun C h => ⟨(norm_nonneg _).trans (h 0 (mem_closedBall_self zero_le_one)),
      fun u m => h u (mem_closedBall_zero_iff.2 m)⟩
theorem scaling {u : κ → ℂ} {t : ℝ} (t0 : 0 < t) (h : ‖u‖ ≤ t) : ∃ v : κ → ℂ, ‖v‖ ≤ 1 ∧ u = (t : ℂ) • v :=
  ⟨(t : ℂ)⁻¹ • u, by rw [norm_smul, norm_inv, Complex.norm_of_nonneg t0.le]; exact (inv_mul_le_one₀ t0).2 h,
    (smul_inv_smul₀ (Complex.ofReal_ne_zero.2 t0.ne') u).symm⟩
theorem homogeneous_polynomial_norm_bound {B : ι → MvPolynomial κ ℂ} (h : ∀ i, (B i).IsHomogeneous w) :
    ∃ C : ℝ, ∀ u : κ → ℂ, ‖fun i => eval u (B i)‖ ≤ C * (1 + ‖u‖) ^ w := (uniform_bound_on_unit_ball B).imp fun C a u => by
  have t0 : 0 < 1 + ‖u‖ := by positivity
  obtain ⟨v, m, e⟩ := scaling t0 (le_add_of_nonneg_left zero_le_one)
  generalize 1 + ‖u‖ = t at t0 e
  rw [e, show (fun i => eval ((t : ℂ) • v) (B i)) = (t : ℂ) ^ w • fun i => eval v (B i) from funext fun i => scaled_matrix (h i) _ v,
    norm_smul, norm_pow, Complex.norm_of_nonneg t0.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (a.2 v m) (by positivity)
theorem monic_homogeneous_norm_bound {P : Polynomial (MvPolynomial κ ℂ)} (m : P.Monic) (h : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u a, u ≠ 0 → P.eval₂ (eval u) a = 0 → ‖a‖ ≤ C * ‖u‖ ^ k := by
  obtain ⟨C, C0, hC⟩ := uniform_bound_on_unit_ball fun i : Fin P.natDegree => P.coeff i
  refine ⟨C + 1, by positivity, fun u a u0 e => ?_⟩
  have t0 := norm_pos_iff.2 u0
  obtain ⟨v, n, e'⟩ := scaling t0 le_rfl
  generalize ‖u‖ = t at t0 e'
  have t1 := Complex.ofReal_ne_zero.2 t0.ne'
  obtain ⟨a, rfl⟩ : ∃ b, a = (t : ℂ) ^ k * b := ⟨_, (mul_div_cancel₀ a (pow_ne_zero k t1)).symm⟩
  rw [e'] at e
  have := Polynomial.IsRoot.norm_lt_cauchyBound (m.map (eval v)).ne_zero ((Polynomial.eval_map _ _).trans
    ((mul_eq_zero.1 ((sc₂ h _ v a).symm.trans e)).resolve_left (pow_ne_zero _ t1)))
  rw [Polynomial.cauchyBound, (m.map _).leadingCoeff, nnnorm_one, div_one, m.natDegree_map] at this
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg t0.le, mul_comm]
  lift C to NNReal using C0
  refine mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (show ‖a‖₊ ≤ C + 1 from
    this.le.trans (add_le_add (Finset.sup_le fun i s => ?_) le_rfl))) (by positivity)
  rw [Polynomial.coeff_map]
  exact (norm_le_pi_norm (fun i : Fin P.natDegree => eval v (P.coeff i)) ⟨i, Finset.mem_range.1 s⟩).trans (hC v n)

def first_coord_increases (κ ι : Type) (j : κ) : Option κ ⊕ ι := .inl (some j)
omit [Fintype κ] [Fintype ι] in
theorem span_membership_set {P : Ideal (MvPolynomial κ ℂ)} (p : P.IsPrime) (B : ι → MvPolynomial κ ℂ) :
    ∃ P' : Ideal (MvPolynomial (Option κ ⊕ ι) ℂ), P'.IsPrime ∧ (∀ q, rename (first_coord_increases κ ι) q ∈ P' ↔ q ∈ P) ∧
      ∀ y, y ∈ zeroLocus ℂ P' ↔ (y ∘ first_coord_increases κ ι) ∈ zeroLocus ℂ P ∧
        ∀ i, y (.inr i) = y (.inl none) * eval (y ∘ first_coord_increases κ ι) (B i) := by
  obtain ⟨R, _, _, _, π, hπ, li⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R) (π : MvPolynomial κ ℂ →ₐ[ℂ] R),
      (∀ q, π q = 0 ↔ q ∈ P) ∧ ∀ u ∈ zeroLocus ℂ P, ∃ ψ : R →ₐ[ℂ] ℂ, ∀ q, ψ (π q) = eval u q :=
    ⟨_, _, Ideal.Quotient.isDomain P, _, Ideal.Quotient.mkₐ ℂ P, fun _ => Ideal.Quotient.eq_zero_iff_mem, fun u m =>
      ⟨Ideal.Quotient.liftₐ P (aeval u) m, fun _ => rfl⟩⟩
  obtain ⟨φ, f1, f2, l_fixes_vector_c⟩ : ∃ φ : MvPolynomial (Option κ ⊕ ι) ℂ →ₐ[ℂ] Polynomial R, φ (X (.inl none)) = Polynomial.X ∧
      (∀ j, φ (X (first_coord_increases κ ι j)) = Polynomial.C (π (X j))) ∧ ∀ i, φ (X (.inr i)) = Polynomial.X * Polynomial.C (π (B i)) :=
    ⟨aeval (Sum.elim (fun o => o.elim Polynomial.X fun j => Polynomial.C (π (X j)))
      fun i => Polynomial.X * Polynomial.C (π (B i))), aeval_X _ _, fun _ => aeval_X _ _, fun _ => aeval_X _ _⟩
  have f_i_nonzero : φ.comp (rename (first_coord_increases κ ι)) = Polynomial.CAlgHom.comp π := algHom_ext fun j => by
    rw [AlgHom.comp_apply, rename_X, f2]; rfl
  have bracket_mul_vec_commute_phi : ∀ q, φ (rename (first_coord_increases κ ι) q) = Polynomial.C (π q) := AlgHom.congr_fun f_i_nonzero
  have bracket_c_a_zero : ∀ q, rename (first_coord_increases κ ι) q ∈ RingHom.ker φ ↔ q ∈ P := fun q => by
    rw [RingHom.mem_ker, bracket_mul_vec_commute_phi, Polynomial.C_eq_zero, hπ]
  refine ⟨RingHom.ker φ, RingHom.ker_isPrime φ, bracket_c_a_zero, fun y => ⟨fun m => ⟨fun q z => ?_, fun i => ?_⟩, fun ⟨m, e⟩ q z => ?_⟩⟩
  · rw [← aeval_rename]; exact m _ ((bracket_c_a_zero q).2 z)
  · have := m (X (.inr i) - X (.inl none) * rename (first_coord_increases κ ι) (B i))
      (RingHom.mem_ker.2 (by rw [map_sub, map_mul, f1, l_fixes_vector_c, bracket_mul_vec_commute_phi, sub_self]))
    rw [map_sub, map_mul, aeval_X, aeval_X, aeval_rename, sub_eq_zero] at this
    exact this
  · obtain ⟨ψ, hψ⟩ := li _ m
    rw [show aeval y = (Polynomial.aevalTower ψ (y (.inl none))).comp φ from algHom_ext (by
      rintro ((_ | j) | i) <;> rw [aeval_X, AlgHom.comp_apply]
      · rw [f1, Polynomial.aevalTower_X]
      · rw [show Sum.inl (some j) = first_coord_increases κ ι j from rfl, f2, Polynomial.aevalTower_C, hψ, eval_X]; rfl
      · rw [l_fixes_vector_c, map_mul, Polynomial.aevalTower_X, Polynomial.aevalTower_C, hψ, e]), AlgHom.comp_apply, RingHom.mem_ker.1 z, map_zero]

theorem valuation_implies (ib : Z.integral_dependence_bounded_ratio) {P : Ideal (MvPolynomial κ ℂ)} (p : P.IsPrime) {a b : MvPolynomial κ ℂ} (n : b ∉ P)
    (B : ι → MvPolynomial κ ℂ) {C : ℝ} (C0 : 0 ≤ C) (h : ∀ u ∈ zeroLocus ℂ P, eval u b ≠ 0 →
      ‖eval u a / eval u b‖ ≤ C * ‖fun i => eval u (B i)‖ ^ k) : ∃ Q : Polynomial (MvPolynomial ι ℂ), Q.Monic ∧
    ∀ u ∈ zeroLocus ℂ P, eval u b ≠ 0 → ∀ s : ℂ, Q.eval₂ (eval (s • fun i => eval u (B i))) (s ^ k * (eval u a / eval u b)) = 0 := by
  obtain ⟨P', p', f1, f2⟩ := span_membership_set p B
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := ib (Option κ ⊕ ι) P' (X (Sum.inl none) ^ k * rename (first_coord_increases κ ι) a)
    (rename (first_coord_increases κ ι) b) (Set.range Sum.inr) p' (mt (f1 b).1 n) fun R => ⟨C * max R 0 ^ k, fun y m index_three r => by
    obtain ⟨m, e⟩ := (f2 y).1 m
    rw [eval_rename] at index_three
    rw [map_mul, map_pow, eval_X, eval_rename, eval_rename, mul_div_assoc, norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (h _ m index_three) (pow_nonneg (norm_nonneg _) _)).trans ?_
    rw [mul_left_comm, ← mul_pow, ← norm_smul]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (le_max_right _ _)).2
      fun i => ?_) k) C0
    rw [Pi.smul_apply, smul_eq_mul, ← e]
    exact (r _ ⟨i, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨g, hg⟩ : ∃ g : Set.range (.inr : ι → Option κ ⊕ ι) → ι, ∀ j, Sum.inr (g j) = j.1 := ⟨_, fun j => j.2.choose_spec⟩
  refine ⟨Q.map (rename g).toRingHom, q_bracket_bound.map _, fun u m index_three s => ?_⟩
  obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ : ∃ y : Option κ ⊕ ι → ℂ, y (.inl none) = s ∧ (y ∘ first_coord_increases κ ι) = u ∧
      ∀ i, y (.inr i) = s * eval u (B i) := ⟨Sum.elim (fun o => o.elim s u) fun i => s * eval u (B i), rfl, rfl, fun _ => rfl⟩
  have := pm_identity y ((f2 y).2 (by rw [one_le_y_x, y2]; exact ⟨m, h_zero_set_cover⟩)) (by rwa [eval_rename, y2])
  rw [map_mul, map_pow, eval_X, eval_rename, eval_rename, one_le_y_x, y2, mul_div_assoc] at this
  have e : (eval (s • fun i => eval u (B i))).comp (rename g).toRingHom = eval fun j : Set.range (.inr : ι → Option κ ⊕ ι) => y j :=
    RingHom.ext fun q => by
      rw [show (fun j : Set.range (.inr : ι → Option κ ⊕ ι) => y j) = (s • fun i => eval u (B i)) ∘ g from
        funext fun j => (congrArg y (hg j)).symm.trans (h_zero_set_cover _)]
      exact eval_rename _ _ q
  rwa [Polynomial.eval₂_map, e]

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
