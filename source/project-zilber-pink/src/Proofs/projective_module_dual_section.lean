module
public import Proofs.graded_reduction_smoothness

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial bounded_height_framework.graded_localization_algebra

variable {R K ι κ θ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]

omit [CharZero K] in
theorem is_localization_away_injective (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) :
    IsLocalization.Away h (adjoin_inverse_eval K h) := by
  have hK : algebraMap R K h ≠ 0 := fun e => hh (hinj (by rw [e, map_zero]))
  have hmem : (algebraMap R K h)⁻¹ ∈ adjoin_inverse_eval K h := Algebra.subset_adjoin rfl
  have key : ∀ x ∈ adjoin_inverse_eval K h, ∃ (n : ℕ) (a : R), x * algebraMap R K h ^ n = algebraMap R K a := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      exact ⟨1, 1, by rw [pow_one, inv_mul_cancel₀ hK, map_one]⟩
    | algebraMap r => exact ⟨0, r, by rw [pow_zero, mul_one]⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, a, ha⟩ := hx
      obtain ⟨k, b, hb⟩ := hy
      refine ⟨n + k, a * h ^ k + b * h ^ n, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨n, a, ha⟩ := hx
      obtain ⟨k, b, hb⟩ := hy
      refine ⟨n + k, a * b, ?_⟩
      rw [map_mul, ← ha, ← hb]
      ring
  refine IsLocalization.Away.mk h ?_ ?_ ?_
  · refine IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext ?_)
    change algebraMap R K h * (algebraMap R K h)⁻¹ = 1
    exact mul_inv_cancel₀ hK
  · rintro ⟨x, hx⟩
    obtain ⟨n, a, ha⟩ := key x hx
    exact ⟨n, a, Subtype.ext ha⟩
  · intro a b hab
    refine ⟨0, ?_⟩
    rw [hinj (congrArg Subtype.val hab)]

omit [CharZero K] in
private theorem witt_polynomial_span_bound (B : Type) [CommRing B] [Algebra B K] (y : ι → K) (m : ℕ) :
    span_power B y m ≤ Submodule.span B (Set.range (finite_product_gaussian_theta_transformations (m := m) y)) := by
  induction m with
  | zero =>
    rw [span_power, pow_zero, Submodule.one_eq_span]
    refine Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨Fin.elim0, by simp [finite_product_gaussian_theta_transformations]⟩
  | succ m ih =>
    rw [span_power, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [finite_product_gaussian_theta_transformations, Fin.prod_univ_castSucc]⟩

omit [CharZero K] in
private theorem projective_module_dual_section (B : Type) [CommRing B] [Algebra B K] [Fintype ι] (y : ι → K) (m : ℕ)
    [Module.Projective B (span_power B y m)] :
    ∃ s : span_power B y m →ₗ[B] ((Fin m → ι) → B),
      ∀ u, ∑ γ, s u γ • (⟨finite_product_gaussian_theta_transformations y γ, finsupp_single_sum_in_chart_scheme_span B y γ⟩ : span_power B y m) = u := by
  let f := Fintype.linearCombination B
    (fun γ : Fin m → ι => (⟨finite_product_gaussian_theta_transformations y γ, finsupp_single_sum_in_chart_scheme_span B y γ⟩ : span_power B y m))
  have hf : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 (witt_polynomial_span_bound B y m hu)
    refine ⟨c, Subtype.ext ?_⟩
    simpa [f, Fintype.linearCombination_apply] using hc
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  exact ⟨s, fun u => by simpa [f, Fintype.linearCombination_apply] using LinearMap.congr_fun hs u⟩

private def orthogonality_condition_gaussian_theta_transformations [Fintype ι] (y : ι → K) (m : ℕ) (v : (Fin m → ι) → R) : Prop :=
  ∀ b : (Fin m → ι) → R, ∑ γ, algebraMap R K (b γ) * finite_product_gaussian_theta_transformations y γ = 0 → ∑ γ, b γ * v γ = 0

omit [CharZero K] in
private theorem valuation_power_factorization {α : Type} [Fintype α] (hinj : Function.Injective (algebraMap R K)) {h : R}
    (hh : h ≠ 0) (f : α → adjoin_inverse_eval K h) :
    ∃ (e : ℕ) (r : α → R), ∀ a, algebraMap R K (r a) = algebraMap R K h ^ e * f a := by
  have := is_localization_away_injective hinj hh
  obtain ⟨⟨_, e, rfl⟩, he⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers h) Finset.univ f
  choose r hr using fun a => he a (Finset.mem_univ a)
  exact ⟨e, r, fun a => by simpa [Algebra.smul_def] using congrArg Subtype.val (hr a)⟩

omit [CharZero K] in
private theorem orthogonality_preservation [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R}
    (hh : h ≠ 0) {y : ι → K} {m : ℕ} {v : (Fin m → ι) → R} (boolean_component_weight : orthogonality_condition_gaussian_theta_transformations y m v)
    (b : (Fin m → ι) → adjoin_inverse_eval K h) (hb : ∑ γ, (b γ : K) * finite_product_gaussian_theta_transformations y γ = 0) :
    ∑ γ, (b γ : K) * algebraMap R K (v γ) = 0 := by
  rw [orthogonality_condition_gaussian_theta_transformations] at boolean_component_weight
  obtain ⟨e, r, hr'⟩ := valuation_power_factorization hinj hh b
  have hK : algebraMap R K h ^ e ≠ 0 := pow_ne_zero _ fun e => hh (hinj (by rw [e, map_zero]))
  have h1 : ∑ γ, r γ * v γ = 0 := boolean_component_weight r (by
    simp_rw [hr', mul_assoc, ← Finset.mul_sum, hb, mul_zero])
  have h2 : algebraMap R K h ^ e * ∑ γ, (b γ : K) * algebraMap R K (v γ) = 0 := by
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, ← hr', ← map_mul, ← map_sum, h1, map_zero]
  exact (mul_eq_zero.1 h2).resolve_left hK

private def twisted_dual_map {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K} {m : ℕ}
    (s : span_power B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) : span_power B y m →ₗ[B] B :=
  ∑ δ, algebraMap R B (v δ) • (LinearMap.proj δ ∘ₗ s)

omit [CharZero K] [Algebra R K] in
private theorem twisted_dual_map_eval {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K}
    {m : ℕ} (s : span_power B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) (u : span_power B y m) :
    twisted_dual_map s v u = ∑ δ, algebraMap R B (v δ) * s u δ := by
  simp [twisted_dual_map, LinearMap.sum_apply, Algebra.smul_def]

omit [CharZero K] in
private theorem twisted_dual_basis_recovery [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0)
    {y : ι → K} {m : ℕ} {s : span_power (adjoin_inverse_eval K h) y m →ₗ[adjoin_inverse_eval K h] ((Fin m → ι) → adjoin_inverse_eval K h)}
    (hs : ∀ u, ∑ γ, s u γ • (⟨finite_product_gaussian_theta_transformations y γ, finsupp_single_sum_in_chart_scheme_span _ y γ⟩ : span_power (adjoin_inverse_eval K h) y m) = u)
    {v : (Fin m → ι) → R} (boolean_component_weight : orthogonality_condition_gaussian_theta_transformations y m v) (γ : Fin m → ι) :
    twisted_dual_map s v ⟨finite_product_gaussian_theta_transformations y γ, finsupp_single_sum_in_chart_scheme_span _ y γ⟩ = algebraMap R _ (v γ) := by
  classical
  set x := s ⟨finite_product_gaussian_theta_transformations y γ, finsupp_single_sum_in_chart_scheme_span _ y γ⟩ with hx
  have h1 : ∑ δ, (x δ : K) * finite_product_gaussian_theta_transformations y δ = finite_product_gaussian_theta_transformations y γ := by
    have := congrArg Subtype.val (hs ⟨finite_product_gaussian_theta_transformations y γ, finsupp_single_sum_in_chart_scheme_span _ y γ⟩)
    simpa [Algebra.smul_def] using this
  have h2 := orthogonality_preservation hinj hh boolean_component_weight (x - Pi.single γ 1) (by
    simp [sub_mul, Finset.sum_sub_distrib, h1, Pi.single_apply, apply_ite (fun z : adjoin_inverse_eval K h => (z : K))])
  apply Subtype.ext
  rw [twisted_dual_map_eval]
  have h3 : ∀ δ, (((x - Pi.single γ (1 : adjoin_inverse_eval K h)) : (Fin m → ι) → adjoin_inverse_eval K h) δ : K) =
      x δ - if δ = γ then 1 else 0 := by
    intro δ
    by_cases e : δ = γ <;> simp [e]
  simp only [h3, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_eq_zero] at h2
  simpa [mul_comm] using h2

omit [Algebra R K] in
private theorem degree_independent_sum_zero (σ : K →+* K) (e : ℕ) (x : ℕ → K) (hx : ∀ d, σ (x d) = 2 ^ (d + e) * x d)
    (D : ℕ) (hs : ∑ d ∈ Finset.range D, x d = 0) : ∀ d ∈ Finset.range D, x d = 0 := by
  classical
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  obtain ⟨d₀, hd₀, hx₀⟩ := kernel_nonzero
  set S := (Finset.range D).filter fun d => x d ≠ 0 with hS
  have hsum : ∑ d ∈ S, x d = 0 := by rw [hS, Finset.sum_filter_ne_zero]; exact hs
  have hinj : Function.Injective fun d : S => (2 : ℚ) ^ ((d : ℕ) + e) := by
    intro a b hab
    have : ((2 ^ ((a : ℕ) + e) : ℕ) : ℚ) = ((2 ^ ((b : ℕ) + e) : ℕ) : ℚ) := by
      push_cast
      exact hab
    exact Subtype.ext (Nat.add_right_cancel (Nat.pow_right_injective le_rfl (Nat.cast_injective this)))
  have hli : LinearIndependent ℚ fun d : S => x d :=
    Module.End.eigenvectors_linearIndependent' σ.toRatAlgHom.toLinearMap _ hinj _ fun d =>
      Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (by
        rw [AlgHom.toLinearMap_apply, RingHom.toRatAlgHom_apply, hx, Rat.smul_def]
        push_cast
        rfl), (Finset.mem_filter.1 d.2).2⟩
  have h1 := Fintype.linearIndependent_iff.1 hli (fun _ => 1) (by
    simp only [one_smul]
    rw [Finset.sum_coe_sort S x]
    exact hsum) ⟨d₀, Finset.mem_filter.2 ⟨hd₀, hx₀⟩⟩
  exact one_ne_zero h1

omit [CharZero K] in
private theorem eigendecomposition_finite_support (σ : K →+* K) (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    (r : R) : ∃ c : ℕ → R, (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧
      ∃ D, (∀ d, D ≤ d → c d = 0) ∧ r = ∑ d ∈ Finset.range D, c d := by
  obtain ⟨D, c, hc, hr⟩ := hR r
  refine ⟨fun d => if d < D then c d else 0, fun d => ?_, D, fun d hd => by simp [not_lt.2 hd], ?_⟩
  · dsimp only
    split_ifs
    · exact hc d
    · simp
  · rw [hr]
    exact Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.1 hd]

private theorem finite_support_sum_truncation {c : ℕ → R} {D D' : ℕ} (hc : ∀ d, D ≤ d → c d = 0) (h : D ≤ D') :
    ∑ d ∈ Finset.range D', c d = ∑ d ∈ Finset.range D, c d :=
  (Finset.sum_subset (Finset.range_subset_range.2 h) fun d _ hd =>
    hc d (not_lt.1 fun h' => hd (Finset.mem_range.2 h'))).symm

omit [CharZero K] in
private theorem monomial_invariance (σ : K →+* K) {y : ι → K} (hy : ∀ a, σ (y a) = y a) {m : ℕ} (γ : Fin m → ι) :
    σ (finite_product_gaussian_theta_transformations y γ) = finite_product_gaussian_theta_transformations y γ := by
  simp [finite_product_gaussian_theta_transformations, map_prod, hy]

private theorem graded_relation_extraction [Fintype ι] (σ : K →+* K) {y : ι → K} (hy : ∀ a, σ (y a) = y a) {m : ℕ}
    {b : (Fin m → ι) → R} (c : (Fin m → ι) → ℕ → R)
    (hc : ∀ γ d, σ (algebraMap R K (c γ d)) = 2 ^ d * algebraMap R K (c γ d)) {D : ℕ}
    (h_entropy_bound_7 : ∀ γ d, D ≤ d → c γ d = 0) (hb : ∀ γ, b γ = ∑ d ∈ Finset.range D, c γ d)
    (hrel : ∑ γ, algebraMap R K (b γ) * finite_product_gaussian_theta_transformations y γ = 0) (d : ℕ) :
    ∑ γ, algebraMap R K (c γ d) * finite_product_gaussian_theta_transformations y γ = 0 := by
  by_cases hd : d < D
  · refine degree_independent_sum_zero σ 0 (fun d => ∑ γ, algebraMap R K (c γ d) * finite_product_gaussian_theta_transformations y γ) (fun d => ?_) D
      ?_ d (Finset.mem_range.2 hd)
    · simp_rw [map_sum, map_mul, hc, monomial_invariance σ hy, add_zero, Finset.mul_sum, mul_assoc]
    · rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← map_sum, ← hb]
      exact hrel
  · simp [h_entropy_bound_7 _ _ (not_lt.1 hd)]

private theorem graded_orthogonality_preservation [Fintype ι] (hinj : Function.Injective (algebraMap R K)) (σ : K →+* K)
    (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    {y : ι → K} (hy : ∀ a, σ (y a) = y a) {m : ℕ} {w : (Fin m → ι) → R} (hw : orthogonality_condition_gaussian_theta_transformations y m w)
    (c : (Fin m → ι) → ℕ → R) (hc : ∀ γ d, σ (algebraMap R K (c γ d)) = 2 ^ d * algebraMap R K (c γ d))
    {D : ℕ} (h_entropy_bound_7 : ∀ γ d, D ≤ d → c γ d = 0) (hwc : ∀ γ, w γ = ∑ d ∈ Finset.range D, c γ d) (d : ℕ) :
    orthogonality_condition_gaussian_theta_transformations y m fun γ => c γ d := by
  intro b hb
  by_cases hd : d < D
  swap
  · simp [h_entropy_bound_7 _ _ (not_lt.1 hd)]
  choose tuple_x hcb E hE h_b_le_e using fun γ => eigendecomposition_finite_support σ hR (b γ)
  set E' := Finset.univ.sup E
  have h_b_sum : ∀ γ, b γ = ∑ e ∈ Finset.range E', tuple_x γ e := fun γ => by
    rw [h_b_le_e γ, finite_support_sum_truncation (hE γ) (Finset.le_sup (Finset.mem_univ γ))]
  have he : ∀ e, ∑ γ, tuple_x γ e * c γ d = 0 := by
    intro e
    have hrel := graded_relation_extraction σ hy tuple_x hcb (fun γ e' coroot_commutes_with_other_e => hE γ e' ((Finset.le_sup
      (Finset.mem_univ γ)).trans coroot_commutes_with_other_e)) h_b_sum hb e
    have hk := hw _ hrel
    refine hinj ?_
    rw [map_zero]
    refine degree_independent_sum_zero σ e (fun d' => algebraMap R K (∑ γ, tuple_x γ e * c γ d')) (fun d' => ?_) D ?_ d
      (Finset.mem_range.2 hd)
    · rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [map_mul, map_mul, hcb, hc, pow_add]
      ring
    · rw [← map_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← hwc]
      rw [hk, map_zero]
  calc ∑ γ, b γ * c γ d = ∑ γ, ∑ e ∈ Finset.range E', tuple_x γ e * c γ d := by simp_rw [h_b_sum, Finset.sum_mul]
    _ = 0 := by rw [Finset.sum_comm]; simp [he]

omit [CharZero K] in
private theorem dual_matrix_orthogonality [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R}
    {y : ι → K} {m : ℕ} (s : span_power (adjoin_inverse_eval K h) y m →ₗ[adjoin_inverse_eval K h] ((Fin m → ι) → adjoin_inverse_eval K h)) (e : ℕ)
    (r : (Fin m → ι) → (Fin m → ι) → R)
    (hr : ∀ γ δ, algebraMap R K (r γ δ) =
      algebraMap R K h ^ e * (s ⟨finite_product_gaussian_theta_transformations y δ, finsupp_single_sum_in_chart_scheme_span _ y δ⟩ γ : K))
    (γ : Fin m → ι) : orthogonality_condition_gaussian_theta_transformations y m (r γ) := by
  intro b hb
  have h0 : ∑ δ, algebraMap R (adjoin_inverse_eval K h) (b δ) •
      (⟨finite_product_gaussian_theta_transformations y δ, finsupp_single_sum_in_chart_scheme_span _ y δ⟩ : span_power (adjoin_inverse_eval K h) y m) = 0 :=
    Subtype.ext (by simpa [Algebra.smul_def] using hb)
  have h1 := congrArg (fun u => (s u γ : K)) h0
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, map_zero, Pi.zero_apply] at h1
  refine hinj ?_
  rw [map_sum, map_zero]
  simp_rw [map_mul, hr, mul_left_comm _ (algebraMap R K h ^ e), ← Finset.mul_sum]
  simp only [smul_eq_mul] at h1
  have h2 : ∑ δ, algebraMap R K (b δ) * (s ⟨finite_product_gaussian_theta_transformations y δ, finsupp_single_sum_in_chart_scheme_span _ y δ⟩ γ : K) = 0 := by
    simpa using h1
  rw [h2, mul_zero]

omit [CharZero K] in
private theorem trace_identity_expansion [Fintype ι] [Fintype θ] {h : R} (hK : algebraMap R K h ≠ 0) {y : ι → K} {m : ℕ}
    (s : span_power (adjoin_inverse_eval K h) y m →ₗ[adjoin_inverse_eval K h] ((Fin m → ι) → adjoin_inverse_eval K h))
    (hs : ∀ u, ∑ γ, s u γ • (⟨finite_product_gaussian_theta_transformations y γ, finsupp_single_sum_in_chart_scheme_span _ y γ⟩ : span_power (adjoin_inverse_eval K h) y m) = u)
    (e : ℕ) (r : (Fin m → ι) × (Fin m → ι) → R)
    (hr : ∀ p, algebraMap R K (r p) =
      algebraMap R K h ^ e * (s ⟨finite_product_gaussian_theta_transformations y p.2, finsupp_single_sum_in_chart_scheme_span _ y p.2⟩ p.1 : K))
    (D : ℕ) (c : (Fin m → ι) × (Fin m → ι) → ℕ → R) (ball_in_set : ∀ p, r p = ∑ d ∈ Finset.range D, c p d)
    (t : θ → R) (w : Fin D → θ → adjoin_inverse_eval K h)
    (hw : ∀ d : Fin D, ∑ a, (w d a : K) * algebraMap R K (t a) ^ (D - (d : ℕ)) = 1)
    (u : span_power (adjoin_inverse_eval K h) y m) :
    (u : K) = ∑ γ, ∑ d : Fin D, ∑ a, (twisted_dual_map s (fun δ => t a ^ (D - (d : ℕ)) * c (γ, δ) d) u : K) *
      ((algebraMap R K h)⁻¹ ^ e * w d a) * finite_product_gaussian_theta_transformations y γ := by
  have hq : (algebraMap R K h)⁻¹ ^ e * algebraMap R K h ^ e = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hK)]
  have h_linear_map : ∀ γ, ∑ δ, (s u δ : K) * (s ⟨finite_product_gaussian_theta_transformations y δ, finsupp_single_sum_in_chart_scheme_span _ y δ⟩ γ : K) = s u γ := by
    intro γ
    have := congrArg (fun x => (s x γ : K)) (hs u)
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simpa using this
  have hfin : ∑ γ, (s u γ : K) * finite_product_gaussian_theta_transformations y γ = u := by
    simpa [Algebra.smul_def] using congrArg Subtype.val (hs u)
  have hγ : ∀ γ, ∑ d : Fin D, ∑ a, (twisted_dual_map s (fun δ => t a ^ (D - (d : ℕ)) * c (γ, δ) d) u : K) *
      ((algebraMap R K h)⁻¹ ^ e * w d a) = s u γ := by
    intro γ
    have hX : ∀ (d : Fin D) a, (twisted_dual_map s (fun δ => t a ^ (D - (d : ℕ)) * c (γ, δ) d) u : K) =
        algebraMap R K (t a) ^ (D - (d : ℕ)) * ∑ δ, algebraMap R K (c (γ, δ) d) * s u δ := by
      intro d a
      rw [twisted_dual_map_eval]
      simp [Finset.mul_sum, mul_assoc]
    calc _ = ∑ d : Fin D, (algebraMap R K h)⁻¹ ^ e * ∑ δ, algebraMap R K (c (γ, δ) d) * s u δ := by
          refine Finset.sum_congr rfl fun d _ => ?_
          simp_rw [hX]
          rw [← mul_one ((algebraMap R K h)⁻¹ ^ e * _), ← hw d, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = (algebraMap R K h)⁻¹ ^ e * ∑ δ, algebraMap R K (r (γ, δ)) * s u δ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [← Finset.sum_mul, ball_in_set (γ, δ), map_sum]
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun d => algebraMap R K (c (γ, δ) d)) D
      _ = ∑ δ, (s u δ : K) * (s ⟨finite_product_gaussian_theta_transformations y δ, finsupp_single_sum_in_chart_scheme_span _ y δ⟩ γ : K) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [hr (γ, δ)]
          linear_combination (s u δ * s ⟨finite_product_gaussian_theta_transformations y δ, finsupp_single_sum_in_chart_scheme_span _ y δ⟩ γ : K) * hq
      _ = _ := h_linear_map γ
  rw [← hfin]
  simp_rw [← Finset.sum_mul, hγ]

omit [Algebra R K] in
private theorem coprime_ideal_inversion {A : Type} [CommRing A] [Fintype θ] (t : θ → A)
    (h_deformation : Ideal.span (Set.range t) = ⊤) (n : ℕ) : ∃ w : θ → A, ∑ a, w a * t a ^ n = 1 := by
  have h1 : Ideal.span (Set.range fun a => t a ^ n) = ⊤ := by
    rw [← Ideal.span_pow_eq_top _ h_deformation n, ← Set.range_comp]
    rfl
  exact Ideal.mem_span_range_iff_exists_fun.1 (h1 ▸ Submodule.mem_top)

omit [CharZero K] in
private theorem inv_power_mem_valuation_ring (h : R) (e : ℕ) : (algebraMap R K h)⁻¹ ^ e ∈ adjoin_inverse_eval K h := by
  have hmem : (algebraMap R K h)⁻¹ ∈ adjoin_inverse_eval K h := Algebra.subset_adjoin rfl
  exact pow_mem hmem e

omit [CharZero K] in
private theorem module_decomposition_with_coefficients [Fintype ι] [Fintype θ] {h : R} (hK : algebraMap R K h ≠ 0) {y : ι → K} {m : ℕ}
    (s : span_power (adjoin_inverse_eval K h) y m →ₗ[adjoin_inverse_eval K h] ((Fin m → ι) → adjoin_inverse_eval K h))
    (hs : ∀ u, ∑ γ, s u γ • (⟨finite_product_gaussian_theta_transformations y γ, finsupp_single_sum_in_chart_scheme_span _ y γ⟩ : span_power (adjoin_inverse_eval K h) y m) = u)
    (e : ℕ) (r : (Fin m → ι) × (Fin m → ι) → R)
    (hr : ∀ p, algebraMap R K (r p) =
      algebraMap R K h ^ e * (s ⟨finite_product_gaussian_theta_transformations y p.2, finsupp_single_sum_in_chart_scheme_span _ y p.2⟩ p.1 : K))
    (D : ℕ) (c : (Fin m → ι) × (Fin m → ι) → ℕ → R) (ball_in_set : ∀ p, r p = ∑ d ∈ Finset.range D, c p d)
    (t : θ → R) (h_deformation : Ideal.span (Set.range fun a => algebraMap R (adjoin_inverse_eval K h) (t a)) = ⊤) :
    ∃ subspace_family_trivial : (Fin m → ι) × Fin D × θ → span_power (adjoin_inverse_eval K h) y m, ∀ u,
      u = ∑ x, twisted_dual_map s (fun δ => t x.2.2 ^ (D - (x.2.1 : ℕ)) * c (x.1, δ) x.2.1) u • subspace_family_trivial x := by
  choose w hw using fun d : Fin D => coprime_ideal_inversion _ h_deformation (D - (d : ℕ))
  have hw' : ∀ d : Fin D, ∑ a, (w d a : K) * algebraMap R K (t a) ^ (D - (d : ℕ)) = 1 := fun d => by
    simpa using congrArg Subtype.val (hw d)
  refine ⟨fun x => (⟨(algebraMap R K h)⁻¹ ^ e, inv_power_mem_valuation_ring h e⟩ * w x.2.1 x.2.2) •
    ⟨finite_product_gaussian_theta_transformations y x.1, finsupp_single_sum_in_chart_scheme_span _ y x.1⟩, fun u => ?_⟩
  apply Subtype.ext
  rw [trace_identity_expansion hK s hs e r hr D c ball_in_set t w hw' u, Fintype.sum_prod_type, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Fintype.sum_prod_type, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Algebra.smul_def, mul_assoc]

theorem projective_module_uniform_bound [Fintype ι] [Finite κ] [Finite θ] (hinj : Function.Injective (algebraMap R K))
    (σ : K →+* K) (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    (y : ι → K) (hy : ∀ a, σ (y a) = y a) (h : κ → R) (hh : ∀ i, h i ≠ 0) (t : θ → R)
    (ht : ∀ a, σ (algebraMap R K (t a)) = 2 * algebraMap R K (t a))
    (h_deformation : ∀ i, Ideal.span (Set.range fun a => algebraMap R (adjoin_inverse_eval K (h i)) (t a)) = ⊤) (m : ℕ)
    (hp : ∀ i, Module.Projective (adjoin_inverse_eval K (h i)) (span_power (adjoin_inverse_eval K (h i)) y m)) :
    ∃ (n d : ℕ) (v : Fin n → (Fin m → ι) → R)
      (l : ∀ i, Fin n → span_power (adjoin_inverse_eval K (h i)) y m →ₗ[adjoin_inverse_eval K (h i)] adjoin_inverse_eval K (h i)),
      (∀ j γ, σ (algebraMap R K (v j γ)) = 2 ^ d * algebraMap R K (v j γ)) ∧
      (∀ i j γ, l i j ⟨finite_product_gaussian_theta_transformations y γ, finsupp_single_sum_in_chart_scheme_span _ _ _⟩ = algebraMap R _ (v j γ)) ∧
      ∀ i, ∃ s : Fin n → span_power (adjoin_inverse_eval K (h i)) y m, ∀ u, u = ∑ j, l i j u • s j := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite θ
  choose s hs using fun i => by
    haveI := hp i
    exact projective_module_dual_section (adjoin_inverse_eval K (h i)) y m
  choose e r hr using fun i => valuation_power_factorization hinj (hh i)
    fun p : (Fin m → ι) × (Fin m → ι) => s i ⟨finite_product_gaussian_theta_transformations y p.2, finsupp_single_sum_in_chart_scheme_span _ y p.2⟩ p.1
  have hk : ∀ i γ, orthogonality_condition_gaussian_theta_transformations y m fun δ => r i (γ, δ) :=
    fun i γ => dual_matrix_orthogonality hinj (s i) (e i) (fun γ δ => r i (γ, δ)) (fun γ δ => hr i (γ, δ)) γ
  choose c hc Dc hdc_2 hrc using fun p : κ × (Fin m → ι) × (Fin m → ι) => eigendecomposition_finite_support σ hR (r p.1 p.2)
  set D := Finset.univ.sup Dc with hD
  have h_coeff_zero_3 : ∀ p d, D ≤ d → c p d = 0 := fun p d hd => hdc_2 p d ((Finset.le_sup (Finset.mem_univ p)).trans hd)
  have ball_in_set : ∀ p, r p.1 p.2 = ∑ d ∈ Finset.range D, c p d := fun p => by
    rw [hrc p, finite_support_sum_truncation (hdc_2 p) (Finset.le_sup (Finset.mem_univ p))]
  have orthogonality_condition : ∀ i γ d, orthogonality_condition_gaussian_theta_transformations y m fun δ => c (i, γ, δ) d := fun i γ d =>
    graded_orthogonality_preservation hinj σ hR hy (hk i γ) (fun δ d => c (i, γ, δ) d) (fun δ d => hc _ d)
      (fun δ d hd => h_coeff_zero_3 _ d hd) (fun δ => ball_in_set (i, γ, δ)) d
  let T := κ × (Fin m → ι) × Fin D × θ
  let h_theta_vanishing_2 : T → (Fin m → ι) → R := fun x δ => t x.2.2.2 ^ (D - x.2.2.1) * c (x.1, x.2.1, δ) x.2.2.1
  have h_intro_88 : ∀ x, orthogonality_condition_gaussian_theta_transformations y m (h_theta_vanishing_2 x) := by
    intro x b hb
    have := orthogonality_condition x.1 x.2.1 x.2.2.1 b hb
    simp only [h_theta_vanishing_2, mul_left_comm _ (t x.2.2.2 ^ _), ← Finset.mul_sum, this, mul_zero]
  have total_coeff_degree : ∀ x γ, σ (algebraMap R K (h_theta_vanishing_2 x γ)) = 2 ^ D * algebraMap R K (h_theta_vanishing_2 x γ) := by
    intro x γ
    simp only [h_theta_vanishing_2, map_mul, map_pow, ht, hc, mul_pow]
    rw [show (2 : K) ^ D = 2 ^ (D - x.2.2.1) * 2 ^ (x.2.2.1 : ℕ) by
      rw [← pow_add, Nat.sub_add_cancel x.2.2.1.2.le]]
    ring
  let eT := Fintype.equivFin T
  refine ⟨Fintype.card T, D, fun j => h_theta_vanishing_2 (eT.symm j), fun i j => twisted_dual_map (s i) (h_theta_vanishing_2 (eT.symm j)),
    fun j γ => total_coeff_degree _ γ, fun i j γ => twisted_dual_basis_recovery hinj (hh i) (hs i) (h_intro_88 _) γ, fun i => ?_⟩
  have hK : algebraMap R K (h i) ≠ 0 := fun e => hh i (hinj (by rw [e, map_zero]))
  obtain ⟨subspace_family_trivial, h_mul_le_16⟩ := module_decomposition_with_coefficients hK (s i) (hs i) (e i) (r i) (hr i) D (fun p => c (i, p))
    (fun p => ball_in_set (i, p)) t (h_deformation i)
  refine ⟨fun j => if (eT.symm j).1 = i then subspace_family_trivial (eT.symm j).2 else 0, fun u0 => ?_⟩
  rw [Equiv.sum_comp eT.symm (fun x => twisted_dual_map (s i) (h_theta_vanishing_2 x) u0 • if x.1 = i then subspace_family_trivial x.2 else 0),
    Fintype.sum_prod_type, Fintype.sum_eq_single i fun i' hi' => Finset.sum_eq_zero fun x _ => by simp [hi']]
  refine (h_mul_le_16 u0).trans (Finset.sum_congr rfl fun x _ => ?_)
  simp [h_theta_vanishing_2]

end bounded_height_framework.gaussian_theta_transformations
