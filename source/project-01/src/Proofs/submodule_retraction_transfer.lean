module
public import Proofs.projective_module_dual_section

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework_2.graded_localization_algebra bounded_height_framework_2.gaussian_theta_transformations

variable {R K ι : Type} [CommRing R] [Field K] [Algebra R K]

def linear_dependence_transfer_simultaneous_vanishing_lift (R : Type) [CommRing R] [Algebra R K] [Fintype ι] (y : ι → K) (m : ℕ) (v : (Fin m → ι) → K) : Prop :=
  ∀ b : (Fin m → ι) → R, ∑ γ, algebraMap R K (b γ) * finsupp_single_sum y γ = 0 → ∑ γ, algebraMap R K (b γ) * v γ = 0

abbrev mk_submodule_element (B : Type) [CommRing B] [Algebra B K] (y : ι → K) {m : ℕ} (γ : Fin m → ι) : span_power B y m :=
  ⟨finsupp_single_sum y γ, finsupp_single_sum_in_chart_scheme_span B y γ⟩

theorem submodule_le_span (B : Type) [CommRing B] [Algebra B K] (y : ι → K) (m : ℕ) :
    span_power B y m ≤ Submodule.span B (Set.range (finsupp_single_sum (m := m) y)) := by
  induction m with
  | zero =>
    rw [span_power, pow_zero, Submodule.one_eq_span]
    refine Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨Fin.elim0, by simp [finsupp_single_sum]⟩
  | succ m ih =>
    rw [span_power, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [finsupp_single_sum, Fin.prod_univ_castSucc]⟩

theorem projective_retraction_exists (B : Type) [CommRing B] [Algebra B K] [Fintype ι] (y : ι → K) (m : ℕ)
    [Module.Projective B (span_power B y m)] :
    ∃ s : span_power B y m →ₗ[B] ((Fin m → ι) → B), ∀ u, ∑ γ, s u γ • mk_submodule_element B y γ = u := by
  let f := Fintype.linearCombination B (fun γ : Fin m → ι => mk_submodule_element B y γ)
  have hf : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 (submodule_le_span B y m hu)
    refine ⟨c, Subtype.ext ?_⟩
    simpa [f, Fintype.linearCombination_apply] using hc
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  exact ⟨s, fun u => by simpa [f, Fintype.linearCombination_apply] using LinearMap.congr_fun hs u⟩

omit [Algebra R K] in
theorem factor_through_power [Algebra R K] {α : Type} [Fintype α]
    (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) (f : α → adjoin_inverse_eval K h) :
    ∃ (e : ℕ) (r : α → R), ∀ a, algebraMap R K (r a) = algebraMap R K h ^ e * f a := by
  have := away_is_localization hinj hh
  obtain ⟨⟨_, e, rfl⟩, he⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers h) Finset.univ f
  choose r hr using fun a => he a (Finset.mem_univ a)
  exact ⟨e, r, fun a => by simpa [Algebra.smul_def] using congrArg Subtype.val (hr a)⟩

theorem linear_dependence_transfer_simultaneous_vanishing_lift.adjoin_inverse_eval [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) {y : ι → K}
    {m : ℕ} {v : (Fin m → ι) → K} (ratio_le_sum_cross : linear_dependence_transfer_simultaneous_vanishing_lift R y m v) (b : (Fin m → ι) → adjoin_inverse_eval K h)
    (hb : ∑ γ, (b γ : K) * finsupp_single_sum y γ = 0) : ∑ γ, (b γ : K) * v γ = 0 := by
  obtain ⟨e, r, hr⟩ := factor_through_power hinj hh b
  have hK : algebraMap R K h ^ e ≠ 0 := pow_ne_zero _ fun e => hh (hinj (by rw [e, map_zero]))
  have h1 := ratio_le_sum_cross r (by simp_rw [hr, mul_assoc, ← Finset.mul_sum, hb, mul_zero])
  simp_rw [hr, mul_assoc, ← Finset.mul_sum] at h1
  exact (mul_eq_zero.1 h1).resolve_left hK

def weighted_projection_map {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K} {m : ℕ}
    (s : span_power B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) : span_power B y m →ₗ[B] B :=
  ∑ δ, algebraMap R B (v δ) • (LinearMap.proj δ ∘ₗ s)

omit [Algebra R K] in
theorem weighted_projection_eval {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K}
    {m : ℕ} (s : span_power B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) (u : span_power B y m) :
    weighted_projection_map s v u = ∑ δ, algebraMap R B (v δ) * s u δ := by
  simp [weighted_projection_map, LinearMap.sum_apply, Algebra.smul_def]

theorem weighted_projection_on_generator [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0)
    {y : ι → K} {m : ℕ} {s : span_power (adjoin_inverse_eval K h) y m →ₗ[adjoin_inverse_eval K h] ((Fin m → ι) → adjoin_inverse_eval K h)}
    (hs : ∀ u, ∑ γ, s u γ • mk_submodule_element (adjoin_inverse_eval K h) y γ = u) {v : (Fin m → ι) → R}
    (ratio_le_sum_cross : linear_dependence_transfer_simultaneous_vanishing_lift R y m fun γ => algebraMap R K (v γ)) (γ : Fin m → ι) :
    weighted_projection_map s v (mk_submodule_element (adjoin_inverse_eval K h) y γ) = algebraMap R _ (v γ) := by
  classical
  set x := s (mk_submodule_element (adjoin_inverse_eval K h) y γ) with hx
  have h1 : ∑ δ, (x δ : K) * finsupp_single_sum y δ = finsupp_single_sum y γ := by
    have := congrArg Subtype.val (hs (mk_submodule_element (adjoin_inverse_eval K h) y γ))
    simpa [Algebra.smul_def] using this
  have h2 := ratio_le_sum_cross.adjoin_inverse_eval hinj hh (x - Pi.single γ 1) (by
    simp [sub_mul, Finset.sum_sub_distrib, h1, Pi.single_apply, apply_ite (fun z : adjoin_inverse_eval K h => (z : K))])
  apply Subtype.ext
  rw [weighted_projection_eval]
  have h3 : ∀ δ, (((x - Pi.single γ (1 : adjoin_inverse_eval K h)) : (Fin m → ι) → adjoin_inverse_eval K h) δ : K) =
      x δ - if δ = γ then 1 else 0 := by
    intro δ
    by_cases e : δ = γ <;> simp [e]
  simp only [h3, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_eq_zero] at h2
  simpa [mul_comm] using h2

theorem linear_map_eq_on_generators {B : Type} [CommRing B] [Algebra B K] [Fintype ι] {y : ι → K} {m : ℕ}
    {s : span_power B y m →ₗ[B] ((Fin m → ι) → B)} (hs : ∀ u, ∑ γ, s u γ • mk_submodule_element B y γ = u)
    {φ ψ : span_power B y m →ₗ[B] B} (h : ∀ γ, φ (mk_submodule_element B y γ) = ψ (mk_submodule_element B y γ)) : φ = ψ := by
  ext u
  rw [← hs u, map_sum, map_sum]
  simp_rw [map_smul, h]

theorem factorization_via_linear_maps [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0)
    {y : ι → K} {m n : ℕ} (F : Fin n → (Fin m → ι) → R)
    (hF : ∀ j, linear_dependence_transfer_simultaneous_vanishing_lift R y m fun γ => algebraMap R K (F j γ))
    (hgen : ∀ a : (Fin m → ι) → adjoin_inverse_eval K h,
      (∀ b : (Fin m → ι) → adjoin_inverse_eval K h, ∑ γ, (b γ : K) * finsupp_single_sum y γ = 0 → ∑ γ, (b γ : K) * a γ = 0) →
        ∃ z : Fin n → adjoin_inverse_eval K h, ∀ γ, (a γ : K) = ∑ j, (z j : K) * algebraMap R K (F j γ))
    [Module.Projective (adjoin_inverse_eval K h) (span_power (adjoin_inverse_eval K h) y m)] :
    ∃ l : Fin n → span_power (adjoin_inverse_eval K h) y m →ₗ[adjoin_inverse_eval K h] adjoin_inverse_eval K h,
      (∀ j γ, l j (mk_submodule_element (adjoin_inverse_eval K h) y γ) = algebraMap R (adjoin_inverse_eval K h) (F j γ)) ∧
      ∃ t : Fin n → span_power (adjoin_inverse_eval K h) y m, ∀ u, u = ∑ j, l j u • t j := by
  obtain ⟨s, hs⟩ := projective_retraction_exists (adjoin_inverse_eval K h) y m
  have hl : ∀ j γ, weighted_projection_map s (F j) (mk_submodule_element (adjoin_inverse_eval K h) y γ) = algebraMap R (adjoin_inverse_eval K h) (F j γ) :=
    fun j γ => weighted_projection_on_generator hinj hh hs (hF j) γ
  refine ⟨fun j => weighted_projection_map s (F j), hl, ?_⟩
  have hypothesis_name : ∀ γ, ∃ z : Fin n → adjoin_inverse_eval K h, ∀ δ,
      (s (mk_submodule_element (adjoin_inverse_eval K h) y δ) γ : K) = ∑ j, (z j : K) * algebraMap R K (F j δ) := by
    intro γ
    refine hgen (fun δ => s (mk_submodule_element (adjoin_inverse_eval K h) y δ) γ) fun b hb => ?_
    have h0 : ∑ δ, b δ • mk_submodule_element (adjoin_inverse_eval K h) y δ = 0 :=
      Subtype.ext (by simpa [Algebra.smul_def] using hb)
    have h1 : ∑ δ, b δ * s (mk_submodule_element (adjoin_inverse_eval K h) y δ) γ = 0 := by
      have := congrArg (fun u => s u γ) h0
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero,
        Pi.zero_apply] using this
    exact_mod_cast congrArg Subtype.val h1
  choose z hz using hypothesis_name
  refine ⟨fun j => ∑ γ, z γ j • mk_submodule_element (adjoin_inverse_eval K h) y γ, fun u => ?_⟩
  have key : ∀ γ, s u γ = ∑ j, z γ j * weighted_projection_map s (F j) u := by
    intro γ
    have e := linear_map_eq_on_generators hs (φ := LinearMap.proj γ ∘ₗ s)
      (ψ := ∑ j, z γ j • weighted_projection_map s (F j)) fun δ => by
        rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sum_apply]
        simp_rw [LinearMap.smul_apply, hl, smul_eq_mul]
        apply Subtype.ext
        rw [hz γ δ]
        push_cast
        rfl
    simpa using LinearMap.congr_fun e u
  conv_lhs => rw [← hs u]
  simp_rw [key, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => by rw [mul_comm]

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
