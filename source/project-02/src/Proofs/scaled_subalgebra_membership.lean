import Proofs.scheme_derivation_covering
import Proofs.valuation_subring_dvr

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory smooth_proper_integral_curve
open Scheme (is_wth_power_form)
open scoped ENNReal NNReal TensorProduct

namespace three_hypotheses_to_opaque_result
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] {d : Derivation E K K}

omit [NumberField E] in
theorem system_eval_scaled {B : Subalgebra (𝓞 E) K} {θ φ : K} {m : ℕ} (P : good_pair_for_derivation d B θ) (h : is_wth_power_form d m φ) :
    ∃ c : 𝓞 E, c ≠ 0 ∧ c • (φ / θ ^ m) ∈ B := P.normal _ fun W hW h_wronskian_vanish => by
  obtain ⟨z, hz, a, ha, rfl⟩ := h W hW
  rw [mul_div_assoc, ← div_pow]
  exact mul_mem ha (pow_mem (P.loc W hW h_wronskian_vanish z hz) m)

theorem module_membership_via_valuation_subrings (B : Submodule (𝓞 E) K) (φ : K)
    (h : ∀ O : ValuationSubring E, O ≠ ⊤ → φ ∈ Submodule.span O (B : Set K)) : φ ∈ B := by
  by_contra hφ
  obtain ⟨P, hP, h1⟩ := Ideal.exists_le_maximal (B.comap (LinearMap.toSpanSingleton (𝓞 E) K φ))
    ((Ideal.ne_top_iff_one _).2 fun e => hφ (by simpa using e))
  let l : IsDedekindDomain.HeightOneSpectrum (𝓞 E) := ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP
    (RingOfIntegers.not_isField E)⟩
  have h0 : ∀ a ∈ l.valuationSubringAtPrime E, ∃ b s : 𝓞 E, s ∉ P ∧ s * a = b := by
    rintro _ ⟨a, s, hs, rfl⟩
    refine ⟨a, s, hs, ?_⟩
    have : algebraMap (𝓞 E) E s ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 fun e => hs (e ▸ P.zero_mem)
    exact (mul_comm _ _).trans (inv_mul_cancel_right₀ this _)
  obtain ⟨c, c1, hc⟩ : ∃ c ∉ P, c • φ ∈ B := by
    refine Submodule.span_induction (p := fun x _ => ∃ c ∉ P, c • x ∈ B) (fun x hx => ⟨1, hP.isPrime.one_notMem,
      by simpa using hx⟩) ⟨1, hP.isPrime.one_notMem, by simp⟩ ?_ ?_ (h (l.valuationSubringAtPrime E) fun e => ?_)
    · rintro x y - - ⟨a, a1, a2⟩ ⟨b, exponential_size_bound, product_le_exponential⟩
      refine ⟨a * b, hP.isPrime.mul_notMem a1 exponential_size_bound, smul_add (a * b) x y ▸ add_mem ?_ (mul_smul a b y ▸ B.smul_mem a product_le_exponential)⟩
      rw [mul_comm, mul_smul]
      exact B.smul_mem b a2
    · rintro a x - ⟨c, c1, c2⟩
      obtain ⟨b, s, s1, s2⟩ := h0 a a.2
      refine ⟨c * s, hP.isPrime.mul_notMem c1 s1, ?_⟩
      rw [mul_smul, show s • a • x = b • x from (smul_smul (s : E) (a : E) x).trans (by rw [s2]; rfl), smul_comm]
      exact B.smul_mem b c2
    · obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.ne_bot
      obtain ⟨b, s, s1, s2⟩ := h0 (x : E)⁻¹ (e ▸ trivial)
      rw [mul_inv_eq_iff_eq_mul₀ (RingOfIntegers.coe_ne_zero_iff.2 x0)] at s2
      exact s1 ((Subtype.ext s2 : s = b * x) ▸ P.mul_mem_left b hx)
  exact c1 (h1 hc)

def closed_under {n : ℕ} (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K) (m : ℕ) (i : Fin n) : Submodule (𝓞 E) K :=
  (Subalgebra.toSubmodule (B i)).comap (LinearMap.mulRight (𝓞 E) (θ i ^ m)⁻¹)

omit [NumberField E] in
theorem scaled_comap_membership_iff {n m : ℕ} {B : Fin n → Subalgebra (𝓞 E) K} {θ : Fin n → K} {i φ} :
    φ ∈ closed_under B θ m i ↔ φ / θ i ^ m ∈ B i := by
  rw [div_eq_mul_inv]; rfl

end three_hypotheses_to_opaque_result
open three_hypotheses_to_opaque_result

theorem three_hypotheses_to_opaque_result : three_hypotheses_dual_height_result := by
  intro k _ hD E K _ _ _ _ hK d t m ht d1 d2 hm φ
  refine ⟨fun n B θ hA h => ⟨fun W hW => ?_, fun O hO W hW => ?_⟩, fun B θ P h => ?_⟩
  · obtain ⟨i, hi⟩ := hA.2 W fun c => hW c
    obtain ⟨z, hz, z0, h1⟩ := (hA.1 i).gen W hW hi
    refine ⟨z, hi hz, _, mul_mem (hi (h i)) (pow_mem h1 m), ?_⟩
    rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ z0, div_mul_cancel₀ _ (pow_ne_zero m (hA.1 i).ne)]
  · obtain ⟨i, hi⟩ := hA.2 W fun c => (hW c).2 (Scheme.valuation_subring_dvr.valuation_subring_membership_valuation_subring_dvr O c)
    obtain ⟨c, hc, u, hu⟩ := (hA.1 i).log W hi
    refine ⟨_, mul_mem (hi (h i)) (pow_mem hc m), u, ?_⟩
    rw [mul_assoc, ← mul_pow, ← hu, div_mul_cancel₀ _ (pow_ne_zero m (hA.1 i).ne)]
  · refine module_membership_via_valuation_subrings (Subalgebra.toSubmodule B) _ fun O hO => ?_
    obtain ⟨c, c0, hc⟩ := system_eval_scaled P h.1
    have h1 := hD E K hK d t m ht d1 d2 hm E K d (by simp) (fun _ => rfl) d2 B θ P O hO (φ / θ ^ m)
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Set.image_id', div_mul_cancel₀ _ (pow_ne_zero m P.ne)] at h1
    exact h1 ((Submodule.smul_mem_iff _ (RingOfIntegers.coe_ne_zero_iff.2 c0)).1 (Submodule.subset_span hc)) (h.2 O hO)

theorem scheme_property_prop_a1 : prop_a1_implication_chain := by
  rintro k hS hR hB E K _ _ _ _ hK d t m ht d1 d2 hm ⟨n, B, θ, hA⟩
  classical
  have h := hS E K hK d t m ht d1 d2 hm
  obtain ⟨r, s, -, hs⟩ := hR E K hK d t m ht d1 d2 hm
  have h1 : ∀ φ, φ ∈ ⨅ i, closed_under B θ m i ↔ ∀ i, φ / θ i ^ m ∈ B i := fun φ => by simp only [Submodule.mem_iInf, scaled_comap_membership_iff]
  have h2 : ((⨅ i, closed_under B θ m i : Submodule (𝓞 E) K) : Set K) ⊆ Submodule.span E (.range s) := fun φ hφ =>
    (hs φ).1 ((h φ).1 n B θ hA ((h1 φ).1 hφ)).1
  refine ⟨⨅ i, closed_under B θ m i, Set.ext fun φ => (h1 φ).trans ⟨(h φ).1 n B θ hA, fun e i => (h φ).2 _ _ (hA.1 i) e⟩,
    hB E K hK _ (Finset.univ.image s) (Finset.univ.image fun i => θ i ^ m) (by simpa using h2) fun φ hφ W hW => ?_,
    fun φ => ⟨fun hφ => ?_, fun hφ => (hs φ).2 (Submodule.span_le.2 h2 hφ)⟩⟩
  · obtain ⟨i, hi⟩ := hA.2 W hW
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), _, hi ((h1 φ).1 hφ i),
      (div_mul_cancel₀ _ (pow_ne_zero m (hA.1 i).ne)).symm⟩
  · choose c c0 hc using fun i => system_eval_scaled (hA.1 i) hφ
    refine (Submodule.smul_mem_iff _ (RingOfIntegers.coe_ne_zero_iff.2 (Finset.prod_ne_zero_iff.2
      fun i (_ : i ∈ Finset.univ) => c0 i))).1 (Submodule.subset_span ((h1 ((∏ i, c i) • φ)).2 fun i => ?_))
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), smul_div_assoc, mul_smul]
    exact (B i).smul_mem (hc i) _

theorem main_implication_chain_result : prop_a3_implication_chain := by
  rintro k hD hM hS E K _ _ _ _ hK d t m ht d1 d2 hm L K' _ _ _ _ _ _ _ _ _ d' e1 e2 eval_one_neg_three_sum_twelve ⟨n, B, θ, hA⟩ O hO φ hφ
  have h := hS E K hK d t m ht d1 d2 hm
  have theta_nonvanishing_teichmuller_lift_congruence : ∀ i, algebraMap K K' (θ i) ^ m ≠ 0 := fun i => pow_ne_zero m ((_root_.map_ne_zero _).2 (hA.1 i).ne)
  have key : ∀ (R : Type) [CommRing R] [Algebra R K'] (S T : Set K) (c : K), (∀ x ∈ S, x * c ∈ T) → ∀ ψ ∈
      Submodule.span R (algebraMap K K' '' S), ψ * algebraMap K K' c ∈ Submodule.span R (algebraMap K K' '' T) :=
    fun R _ _ S T c hc ψ hψ => Submodule.span_le (p := .comap (LinearMap.mulRight R (algebraMap K K' c))
      (Submodule.span R (algebraMap K K' '' T))).2 (by
      rintro _ ⟨x, hx, rfl⟩
      exact Submodule.subset_span ⟨_, hc x hx, map_mul _ _ _⟩) hψ
  have h0 : ∀ i, ∀ x ∈ kahler_span d m, x * (θ i ^ m)⁻¹ ∈ (B i : Set K) := fun i x hx =>
    div_eq_mul_inv x _ ▸ (h x).2 _ _ (hA.1 i) hx
  refine ⟨fun hl => Submodule.span_mono (Set.image_mono fun x hx => (h x).1 n B θ hA fun i =>
    scaled_comap_membership_iff.1 ((Submodule.mem_iInf _).1 hx i)) (hM E K hK d t m ht d1 d2 hm L K' d' e1 e2 eval_one_neg_three_sum_twelve n (closed_under B θ m) O φ
      fun i => ?_), fun hl W hW => ?_⟩
  · have e : φ * algebraMap K K' (θ i ^ m)⁻¹ * algebraMap K K' (θ i) ^ m = φ := by
      rw [map_inv₀, map_pow, inv_mul_cancel_right₀ (theta_nonvanishing_teichmuller_lift_congruence i)]
    have h1 := key O _ (closed_under B θ m i) (θ i ^ m) (fun x hx => scaled_comap_membership_iff.2 (by
      rwa [mul_div_cancel_right₀ _ (pow_ne_zero m (hA.1 i).ne)])) _ (hD E K hK d t m ht d1 d2 hm L K' d' e1 e2 eval_one_neg_three_sum_twelve _ _
        (hA.1 i) O hO _ (key L _ _ _ (h0 i) φ hφ) (by rwa [e]))
    rwa [map_pow, e] at h1
  · obtain ⟨i, hi⟩ := hA.2 (W.comap (algebraMap K K')) fun c => by
      have := (hW _).2 (Scheme.valuation_subring_dvr.valuation_subring_membership_valuation_subring_dvr O (algebraMap (𝓞 E) (𝓞 L) c))
      exact (congrArg (· ∈ W) ((IsScalarTower.algebraMap_apply E L K' c).symm.trans
        (IsScalarTower.algebraMap_apply E K K' c))).mp this
    obtain ⟨c, hc, u, hu⟩ := (hA.1 i).log _ hi
    have h1 : φ * algebraMap K K' (θ i ^ m)⁻¹ ∈ W := by
      refine Submodule.span_induction (p := fun x _ => x ∈ W) ?_ W.zero_mem (fun _ _ _ _ => add_mem)
        (fun a x _ hx => ?_) (key O _ _ _ (h0 i) φ hl)
      · rintro _ ⟨x, hx, rfl⟩
        exact hi hx
      · exact Algebra.smul_def a x ▸ mul_mem ((hW a).2 a.2) hx
    refine ⟨_, mul_mem h1 (pow_mem (show algebraMap K K' c ∈ W from hc) m), algebraMap K K' u, ?_⟩
    rw [e2, ← map_div₀, mul_assoc, ← mul_pow, ← map_mul, ← hu, map_inv₀, map_pow, inv_mul_cancel_right₀ (theta_nonvanishing_teichmuller_lift_congruence i)]

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
