import Proofs.filtration_weight_eigenvalue
import Proofs.ultrafilter_approximation

set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]
open Filter

theorem ultrafilter_character_bound {ι A : Type} [Fintype ι] (𝒰 : Ultrafilter A) (χ : A → Option ι → ℝ) (h0 : ∀ y, χ y none = 1)
    (pos : ∀ᶠ y in (𝒰 : Filter A), ∀ i, 0 < χ y i) : ∃ (a : Option ι → ℤ) (ψ : A → ℤ → ℝ) (C : ℝ), 0 < C ∧ a none = 0 ∧
      (∀ᶠ y in (𝒰 : Filter A), ∀ i, 1 ≤ C * Real.exp (ψ y (a i)) ^ 2 * χ y i) ∧
      (∀ (γ : ℝ) i j k l, 0 < γ → (∀ᶠ y in (𝒰 : Filter A), γ * (χ y k * χ y l) ≤ χ y i * χ y j) → a i + a j ≤ a k + a l) ∧
      (∀ y, ψ y 0 = 0 ∧ ∀ b ∈ Set.range a, ∀ c ∈ Set.range a, b + c ∈ Set.range a → ψ y (b + c) = ψ y b + ψ y c) ∧
      ∀ b ∈ Set.range a, ∀ c ∈ Set.range a, c < b → Tendsto (fun y => ψ y b - ψ y c) (𝒰 : Filter A) atTop := by
  classical
  obtain ⟨a, φ, C, Z_satisfies_relation, h⟩ := ultrafilter_approximation.scale_factor _ A 𝒰 fun y i => -Real.log (χ y i) / 2
  have nb : ∀ {f : A → ℝ} (B : ℝ), Tendsto f (𝒰 : Filter A) atTop → ¬ ∀ᶠ y in (𝒰 : Filter A), f y ≤ B := fun B t k =>
    let ⟨_, u, v⟩ := (k.and (t.eventually_gt_atTop B)).exists
    u.not_gt v
  have s1 : ∀ (i : Option ι) (s : ℤ), ∑ x, |(Pi.single i s : Option ι → ℤ) x| = |s| := fun i s => by
    simp [Pi.single_apply, apply_ite abs]
  have h1 : ∀ s : ℤ, |s| ≤ 4 → (s * a none = 0 → ∀ y, s * φ y none = 0) ∧
      (0 < s * a none → Tendsto (fun y => s * φ y none) (𝒰 : Filter A) atTop) := fun s hs => by
    simpa [Pi.single_apply, -mul_eq_zero] using h (Pi.single none s) ((s1 _ s).trans_le hs)
  have n0 : ∀ᶠ y in (𝒰 : Filter A), |φ y none| ≤ C := Z_satisfies_relation.mono fun y k => by simpa [h0] using k none
  have a0 : a none = 0 := le_antisymm
    (le_of_not_gt fun k => nb C ((h1 1 (by simp)).2 (by simpa using k)) (n0.mono fun y k => by simpa using (abs_le.1 k).2))
    (le_of_not_gt fun k => nb C ((h1 (-1) (by simp)).2 (by simpa using k))
      (n0.mono fun y k => by simpa using (abs_le'.1 k).2))
  have p0 : ∀ y, φ y none = 0 := fun y => by simpa using (h1 1 (by simp)).1 (by simp [a0]) y
  have h4 : ∀ i j k l, (a i + a j - a k - a l = 0 → ∀ y, φ y i + φ y j - φ y k - φ y l = 0) ∧ (0 < a i + a j - a k - a l →
      Tendsto (fun y => φ y i + φ y j - φ y k - φ y l) (𝒰 : Filter A) atTop) := fun i j k l => by
    have tr : ∀ p q r s : ℤ, |p + q - r - s| ≤ |p| + |q| + |r| + |s| := fun p q r s =>
      (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have := h (fun x => (Pi.single i 1 : Option ι → ℤ) x + (Pi.single j 1 : Option ι → ℤ) x -
      (Pi.single k 1 : Option ι → ℤ) x - (Pi.single l 1 : Option ι → ℤ) x) (by
        refine (Finset.sum_le_sum fun x _ => tr _ _ _ _).trans ?_
        simp only [Finset.sum_add_distrib, s1]
        norm_num)
    simpa only [Pi.single_apply, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Int.cast_sub,
      Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] using this
  have e : ∀ y i, φ y (Function.invFun a (a i)) = φ y i := fun y i => by
    have := (h4 (Function.invFun a (a i)) none i none).1 (by rw [Function.invFun_eq (f := a) ⟨i, rfl⟩]; ring) y
    linarith
  refine ⟨a, fun y b => φ y (Function.invFun a b), Real.exp (2 * C), Real.exp_pos _, a0, ?_, fun γ i j k l h_gamma_nonneg hy => ?_,
    fun y => ⟨(a0 ▸ e y none :).trans (p0 y), ?_⟩, ?_⟩
  · filter_upwards [Z_satisfies_relation, pos] with y n p i
    rw [e, ← Real.exp_nat_mul, ← Real.exp_log (p i), ← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
    push_cast
    linarith [(abs_le.1 (n i)).2]
  · refine le_of_not_gt fun q => nb (4 * C - Real.log γ / 2) ((h4 i j k l).2 (by omega)) ?_
    filter_upwards [Z_satisfies_relation, pos, hy] with y n p q
    have := Real.log_le_log (mul_pos h_gamma_nonneg (mul_pos (p k) (p l))) q
    rw [Real.log_mul h_gamma_nonneg.ne' (mul_pos (p k) (p l)).ne', Real.log_mul (p k).ne' (p l).ne',
      Real.log_mul (p i).ne' (p j).ne'] at this
    linarith [(abs_le.1 (n i)).1, (abs_le.1 (n j)).1, (abs_le.1 (n k)).2, (abs_le.1 (n l)).2]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ⟨k, q⟩
    have := (h4 i j k none).1 (by omega) y
    simp only [← q, e]
    linarith [p0 y]
  · rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ q
    simpa only [e, p0, add_zero, sub_zero] using (h4 i none k none).2 (by omega)

variable {ι A : Type} (bs : Basis ι ℝ G) (a : Option ι → ℤ)
def analytic_continuation_data (b : ℤ) : Submodule ℝ G := ⨅ i, ⨅ _ : a (some i) < b, LinearMap.ker (bs.coord i)
variable {bs a}
theorem filtered_submodule_membership_filtration_weight_decomposition {b : ℤ} {x : G} : x ∈ analytic_continuation_data bs a b ↔ ∀ i, bs.repr x i ≠ 0 → b ≤ a (some i) := by
  simp only [analytic_continuation_data, Submodule.mem_iInf, LinearMap.mem_ker, Basis.coord_apply]
  exact ⟨fun h i n => le_of_not_gt fun k => n (h i k), fun h i k => by_contra fun n => (h i n).not_gt k⟩
theorem basis_element_in_filtered_submodule (i : ι) : bs i ∈ analytic_continuation_data bs a (a (some i)) := filtered_submodule_membership_filtration_weight_decomposition.2 fun j h => by
  classical
  rw [bs.repr_self, Finsupp.single_apply_ne_zero] at h
  exact h.1 ▸ le_rfl
theorem filtered_submodule_antitone : Antitone (analytic_continuation_data bs a) := fun _ _ h _ m => filtered_submodule_membership_filtration_weight_decomposition.2 fun i n => h.trans (filtered_submodule_membership_filtration_weight_decomposition.1 m i n)
variable [Fintype ι]
theorem filtered_submodule_minimal {b : ℤ} {P : Submodule ℝ G} (h : ∀ i, b ≤ a (some i) → bs i ∈ P) : analytic_continuation_data bs a b ≤ P := fun x m => by
  rw [← bs.sum_repr x]
  refine sum_mem fun i _ => ?_
  by_cases n : bs.repr x i = 0
  · simp [n]
  · exact smul_mem _ _ (h i (filtered_submodule_membership_filtration_weight_decomposition.1 m i n))

variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : A → G →ₗ[ℝ] G} {𝒰 : Ultrafilter A} {χ : A → Option ι → ℝ} {c : ℝ}
theorem galois_equiv_iff [FiniteDimensional ℝ G] (c0 : 0 < c) (h0 : ∀ y, χ y none = 1) (a0 : a none = 0)
    (val : ∀ (γ : ℝ) i j k l, 0 < γ → (∀ᶠ y in (𝒰 : Filter A), γ * (χ y k * χ y l) ≤ χ y i * χ y j) → a i + a j ≤ a k + a l)
    (red : ∀ᶠ y in (𝒰 : Filter A), cartan_involution_structure κ (θ y) ∧ (∀ i, 0 < χ y i) ∧ (∀ i, c * quasi_parallelogram_law κ (θ y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ quasi_parallelogram_law κ (θ y) x x) : filtration_structure_filtration_weight_decomposition (analytic_continuation_data bs a) ∧ Dual κ (analytic_continuation_data bs a) ∧
      (∀ q : G →ₗ[ℝ] G, (∀ᶠ y in (𝒰 : Filter A), ∀ x, quasi_parallelogram_law κ (θ y) (q x) (q x) ≤ quasi_parallelogram_law κ (θ y) x x) →
        ∀ b, ∀ x ∈ analytic_continuation_data bs a b, q x ∈ analytic_continuation_data bs a b) ∧
      ∀ z, (∀ᶠ y in (𝒰 : Filter A), θ y z = z) → z ∈ analytic_continuation_data bs a 0 := by
  have sz : ∀ (γ : ℝ) x i j l b, 0 < γ → b ≤ a i + a j - a l →
      (∀ᶠ y in (𝒰 : Filter A), γ * (quasi_parallelogram_law κ (θ y) x x * χ y l) ≤ χ y i * χ y j) → x ∈ analytic_continuation_data bs a b := fun γ x i j l b h_gamma_nonneg hb h =>
    filtered_submodule_membership_filtration_weight_decomposition.2 fun k n => by
      have := val (γ * (c * bs.repr x k ^ 2)) i j (some k) l (by positivity) ((h.and red).mono fun y q =>
        le_trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (q.2.2.2.2 x k) (q.2.2.1 l).le) h_gamma_nonneg.le)) q.1)
      omega
  have two : ∀ᶠ y in (𝒰 : Filter A), ∀ i j, c ^ 2 * (quasi_parallelogram_law κ (θ y) (bs i) (bs i) * quasi_parallelogram_law κ (θ y) (bs j) (bs j)) ≤
      χ y (some i) * χ y (some j) := red.mono fun y q i j => le_trans (le_of_eq (by ring))
    (mul_le_mul (q.2.2.1 i) (q.2.2.1 j) (mul_nonneg c0.le (q.1.twisted_form_nonneg _)) (q.2.1 _).le)
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => |a i|).bddAbove
  replace hB := fun i => abs_le.1 (hB ⟨some i, rfl⟩)
  refine ⟨⟨filtered_submodule_antitone, ⟨B + 1, le_bot_iff.1 (filtered_submodule_minimal fun i h => by have := hB i; omega),
    top_le_iff.1 fun x _ => filtered_submodule_membership_filtration_weight_decomposition.2 fun i _ => by have := hB i; omega⟩, fun b b' x hx z hz => ?_⟩,
    fun b x => ⟨fun hx u hu => ?_, fun h => ?_⟩, fun q h b => filtered_submodule_minimal (P := (analytic_continuation_data bs a b).comap q) fun i k =>
      sz c _ (some i) none none b c0 (by omega) ((h.and red).mono fun y p => ?_), fun z h =>
      sz (|κ z z| + 1)⁻¹ z none none none 0 (by positivity) (by omega) (h.mono fun y p => ?_)⟩
  · refine filtered_submodule_minimal (P := (analytic_continuation_data bs a (b + b')).comap (ad x)) (fun j hj => ?_) hz
    show ⁅x, bs j⁆ ∈ analytic_continuation_data bs a (b + b')
    rw [← lie_skew, neg_mem_iff]
    refine filtered_submodule_minimal (P := (analytic_continuation_data bs a (b + b')).comap (ad (bs j))) (fun i hi => sz (c ^ 2) _ (some j) (some i) none _
      (by positivity) (by omega) ((two.and red).mono fun y p => le_trans ?_ (p.1 j i))) hx
    rw [h0, mul_one]
    exact mul_le_mul_of_nonneg_left (p.2.1.has_transition _ _) (by positivity)
  · refine filtered_submodule_minimal (P := LinearMap.ker (κ u)) (fun j hj => ?_) hx
    refine filtered_submodule_minimal (P := LinearMap.ker (κ.flip (bs j))) (fun i hi => by_contra fun n : κ (bs i) (bs j) ≠ 0 => ?_) hu
    have := val (c ^ 2 * κ (bs i) (bs j) ^ 2) (some i) (some j) none none (by positivity) ((two.and red).mono
      fun y p => le_trans (by
        have := p.2.1.cons_bit (bs i) (θ y (bs j))
        rw [p.2.1.twisted_form_theta_invariant, cartan_involution_structure.twisted_bilinear_form_eval, p.2.1.sq, neg_sq] at this
        rw [h0, mul_one, mul_one]
        exact mul_le_mul_of_nonneg_left this (by positivity)) (p.1 i j))
    omega
  · by_cases x0 : x = 0
    · exact x0 ▸ zero_mem _
    obtain ⟨i, hi⟩ := (Ultrafilter.eventually_exists_iff (P := fun i y => κ (bs i) x ≠ 0 ∧
      c / (Fintype.card ι * κ (bs i) x) ^ 2 * (quasi_parallelogram_law κ (θ y) x x * χ y (some i)) ≤ χ y none * χ y none)).1 (red.mono fun y p => by
        have q0 := p.1.p_inv_positive x0
        have e : quasi_parallelogram_law κ (θ y) x x = ∑ i, -(bs.repr (θ y x) i * κ (bs i) x) := by
          conv_lhs => rw [cartan_involution_structure.twisted_bilinear_form_eval, p.1.symm, ← bs.sum_repr (θ y x)]
          simp [-Basis.sum_repr]
        obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => -(bs.repr (θ y x) i * κ (bs i) x))
          (Finset.nonempty_of_sum_ne_zero (e ▸ q0.ne'))
        have k := e.trans_le (Finset.sum_le_card_nsmul _ _ _ hi)
        rw [nsmul_eq_mul, Finset.card_univ, mul_neg, mul_left_comm] at k
        have n : Fintype.card ι * κ (bs i) x ≠ 0 := fun z => by simp only [z, mul_zero, neg_zero] at k; linarith
        refine ⟨i, right_ne_zero_of_mul n, ?_⟩
        have l := p.2.2.2 (θ y x) i
        rw [p.1.twisted_form_theta_invariant] at l
        rw [h0, mul_one, div_mul_eq_mul_div, div_le_one (by positivity)]
        refine le_of_mul_le_mul_left ?_ q0
        nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0.le k 2) (mul_pos c0 (p.2.1 (some i))).le,
          mul_le_mul_of_nonneg_right l (sq_nonneg (Fintype.card ι * κ (bs i) x))])
    obtain ⟨_, n, -⟩ := hi.exists
    have : Nonempty ι := ⟨i⟩
    have : ¬ b + 1 ≤ a (some i) := fun k => n (h _ (filtered_submodule_antitone k (basis_element_in_filtered_submodule i)))
    exact sz _ x none none (some i) _ (by positivity) (by omega) (hi.mono fun _ p => p.2)
  · rw [h0, mul_one, mul_one]
    exact (mul_le_mul_of_nonneg_left (p.1 _) c0.le).trans (p.2.2.2.1 i)
  · rw [h0, mul_one, mul_one, cartan_involution_structure.twisted_bilinear_form_eval, p, inv_mul_le_iff₀ (by positivity)]
    linarith [neg_le_abs (κ z z)]

omit [Fintype ι] in
theorem nonzero_eigenvector_range_condition {θ : G →ₗ[ℝ] G} (C : cartan_involution_structure κ θ) (F : filtration_structure_filtration_weight_decomposition (analytic_continuation_data bs a)) (D : Dual κ (analytic_continuation_data bs a)) (b : ℤ) :
    ∀ x ∈ to_onnf_abbrev (analytic_continuation_data bs a) θ b, x ≠ 0 → b ∈ Set.range a := fun x m n => by_contra fun k => n (C.q_vanishes_beyond_n
  (pairing_vanishes_above_degree F D m (lt_add_one b) (filtered_submodule_membership_filtration_weight_decomposition.2 fun i h => lt_of_le_of_ne (filtered_submodule_membership_filtration_weight_decomposition.1 m.1 i h) fun e => k ⟨_, e.symm⟩)))

end almost_complex_lattice_automorphic.N.A
