module

public import Proofs.over_predicate_witt_ring
public import Proofs.equiv_group_action_support

@[expose] public section

open Filter Finsupp
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ}

abbrev supported_submodule_module_map_teichmuller (p m : ℕ) (S : Set ℕ) : theta_function_properties_trace_identities_and_valuation_bounds p m := Finsupp.supported _ _ S

theorem mem_support_iff_vanishes_outside {S : Set ℕ} {v : localization_at_prime_derivation_existence_localization p m} : v ∈ supported_submodule_module_map_teichmuller p m S ↔ ∀ l, l ∉ S → v l = 0 :=
  Finsupp.mem_supported' _ _

theorem single_mem_supported_2 {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) ∈ supported_submodule_module_map_teichmuller p m S :=
  Finsupp.single_mem_supported _ _ h

theorem span_mono_2 {S T : Set ℕ} (h : S ⊆ T) : supported_submodule_module_map_teichmuller p m S ≤ supported_submodule_module_map_teichmuller p m T :=
  Finsupp.supported_mono h

theorem span_map_le {S : Set ℕ} {f : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m} {N : theta_function_properties_trace_identities_and_valuation_bounds p m}
    (h : ∀ l ∈ S, f (single_finsupp_probabilistic_independence_bounds l) ∈ N) : (supported_submodule_module_map_teichmuller p m S).map f ≤ N := by
  rw [supported_submodule_module_map_teichmuller, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  exact fun _ ⟨l, hl, e⟩ => e ▸ h l hl

theorem map_congr_on_fg {B : theta_function_properties_trace_identities_and_valuation_bounds p m} {f g : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m}
    (h : ∀ v ∈ B, f v = g v) : B.map f = B.map g := by
  ext
  exact exists_congr fun y => and_congr_right fun hy => by rw [h y hy]

theorem fg_bounded_by_span_finset {B : theta_function_properties_trace_identities_and_valuation_bounds p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ supported_submodule_module_map_teichmuller p m s := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v boolean_component_weight => mem_support_iff_vanishes_outside.2 fun l hl =>
    Finsupp.notMem_support_iff.1 fun h' => hl (Finset.mem_biUnion.2 ⟨v, boolean_component_weight, h'⟩)⟩

theorem finsupp_agree_on_finset (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def valuation_comap_le (S : Set ℕ) [DecidablePred (· ∈ S)] : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem filter_supported_apply (S : Set ℕ) [DecidablePred (· ∈ S)] (v : localization_at_prime_derivation_existence_localization p m) (l : ℕ) :
    valuation_comap_le S v l = if l ∈ S then v l else 0 := rfl

theorem proj_on_span_id {S : Set ℕ} [DecidablePred (· ∈ S)] {v : localization_at_prime_derivation_existence_localization p m} (h : v ∈ supported_submodule_module_map_teichmuller p m S) :
    valuation_comap_le S v = v := by
  ext l
  rw [filter_supported_apply]
  split_ifs with hl
  exacts [rfl, (mem_support_iff_vanishes_outside.1 h l hl).symm]

theorem proj_on_complement_zero {S : Set ℕ} [DecidablePred (· ∈ S)] {v : localization_at_prime_derivation_existence_localization p m}
    (h : v ∈ supported_submodule_module_map_teichmuller p m Sᶜ) : valuation_comap_le S v = 0 := by
  ext l
  rw [filter_supported_apply]
  split_ifs with hl
  exacts [mem_support_iff_vanishes_outside.1 h l (not_not.2 hl), rfl]

theorem update_at_index_module_map_teichmuller (a : ℕ) (v : localization_at_prime_derivation_existence_localization p m) (l : ℕ) : existence_of_commuting_projection a v l = if l = a then 0 else v l := by
  rcases eq_or_ne l a with rfl | h
  · simp [existence_of_commuting_projection]
  · simp [existence_of_commuting_projection, Finsupp.single_apply, h, h.symm]

def trace_zero_norm_bound (φ : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m) (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (single_finsupp_probabilistic_independence_bounds l) = 0) : transfer_structure_congruence p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change single_finsupp_probabilistic_independence_bounds l + φ (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds l
      rw [hl, add_zero]⟩

theorem nilpotent_map_preserves_relation {φ : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (single_finsupp_probabilistic_independence_bounds l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (single_finsupp_probabilistic_independence_bounds l) ∈ level_set_submodule p m k (k l)) :
    level_set_preservation_module_map_teichmuller (trace_zero_norm_bound φ h2 h0) k k := fun c => by
  have hN : ∀ v ∈ level_set_submodule p m k c, φ v ∈ level_set_submodule p m k c := fun v boolean_component_weight =>
    span_map_le (S := {l | k l = c}) (fun l hl => hl ▸ hk l) (Submodule.mem_map_of_mem boolean_component_weight)
  refine g_map_eq_of_equiv fun v => ⟨fun h => ?_, fun h => add_mem h (hN v h)⟩
  change v + φ v ∈ _ at h
  simpa [h2] using sub_mem h (hN _ h)

variable [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

theorem fg_of_le_fg {N N' : theta_function_properties_trace_identities_and_valuation_bounds p m} (h : N'.FG) (le : N ≤ N') : N.FG :=
  Submodule.FG.of_le h le

namespace equivariant_zeta_structure
namespace divisibility_condition_algebra
variable {k k' : ℕ →₀ ℤ} {B : theta_function_properties_trace_identities_and_valuation_bounds p m}

theorem congr (hB : B.FG) (e : B ≤ supported_submodule_module_map_teichmuller p m {l | k l = k' l}) (h : X.divisibility_condition_algebra k B) :
    X.divisibility_condition_algebra k' B := by
  simpa using h.add (divisibility_condition_intro (.inl hB) (bounded_by_delta_implies_property (c := 0) fun v boolean_component_weight =>
    mem_single_support_iff.2 fun l hl => mem_support_iff_vanishes_outside.1 (e boolean_component_weight) l fun h' => hl (by simp [show k l = k' l from h']))
    : X.divisibility_condition_algebra (k' - k) B)

theorem map_complement (hB : B.FG) (h : X.divisibility_condition_algebra k B) (s : Finset ℕ) : X.divisibility_condition_algebra k (B.map (valuation_comap_le (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    convert h using 1
    rw [map_congr_on_fg (g := LinearMap.id) fun v _ => by ext l; simp [filter_supported_apply], Submodule.map_id]
  | insert a s ha ih =>
    convert (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_ using 1
    · rw [← Submodule.map_comp]
      refine map_congr_on_fg fun v _ => ?_
      ext l
      by_cases hl : l = a <;> by_cases hs : l ∈ s <;> simp [filter_supported_apply, update_at_index_module_map_teichmuller, hl, hs]
    · rintro _ ⟨v, -, rfl⟩
      refine mem_support_iff_vanishes_outside.2 fun l hl => ?_
      obtain rfl : l = a := by_contra fun hla => hl (Finsupp.erase_ne hla)
      simp [update_at_index_module_map_teichmuller]

theorem predicate_monotone_in_radius_v2 (hB : B.FG) (h : X.divisibility_condition_algebra k B) (s : Finset ℕ) : X.divisibility_condition_algebra k (B ⊓ supported_submodule_module_map_teichmuller p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    have e : B ⊓ supported_submodule_module_map_teichmuller p m (↑(insert a s))ᶜ = B ⊓ supported_submodule_module_map_teichmuller p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, mem_support_iff_vanishes_outside, hyp_one_iff_vanishes, Set.mem_compl_iff, not_not,
        Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
      exact ⟨fun ⟨boolean_component_weight, h⟩ => ⟨⟨boolean_component_weight, fun l hl => h l (.inr hl)⟩, h a (.inl rfl)⟩,
        fun ⟨⟨boolean_component_weight, h⟩, ha⟩ => ⟨boolean_component_weight, fun l hl => hl.elim (· ▸ ha) (h l)⟩⟩
    rw [e]
    refine (ih.good_map_inter (fg_of_le_fg hB inf_le_left) a).congr
      (fg_of_le_fg hB (inf_le_left.trans inf_le_left)) fun v boolean_component_weight => mem_support_iff_vanishes_outside.2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun hla => hl (Finsupp.erase_ne hla)
    exact hyp_one_iff_vanishes.1 boolean_component_weight.2

theorem map_finite (hB : B.FG) {s : Finset ℕ} (hs : B ≤ supported_submodule_module_map_teichmuller p m s)
    {f : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m} (hf : ∀ l ∈ s, f (single_finsupp_probabilistic_independence_bounds l) ∈ supported_submodule_module_map_teichmuller p m (↑s)ᶜ)
    (hk : ∀ l ∈ s, f (single_finsupp_probabilistic_independence_bounds l) ∈ level_set_submodule p m k (k l)) (h : X.divisibility_condition_algebra k B) : X.divisibility_condition_algebra k (B.map f) := by
  have fs : ∀ {w : localization_at_prime_derivation_existence_localization p m}, w ∈ supported_submodule_module_map_teichmuller p m s → f w ∈ supported_submodule_module_map_teichmuller p m (↑s)ᶜ := fun hw =>
    span_map_le hf (Submodule.mem_map_of_mem hw)
  have global_lift_condition : ∀ w : localization_at_prime_derivation_existence_localization p m, valuation_comap_le (↑s) w ∈ supported_submodule_module_map_teichmuller p m s := fun w =>
    mem_support_iff_vanishes_outside.2 fun _ hl => if_neg hl
  have h2 : ∀ v, (f ∘ₗ valuation_comap_le (↑s)) ((f ∘ₗ valuation_comap_le (↑s)) v) = 0 := fun v => by
    simp only [LinearMap.comp_apply]
    rw [proj_on_complement_zero (fs (global_lift_condition v)), map_zero]
  have h0 : ∀ᶠ l in atTop, (f ∘ₗ valuation_comap_le (↑s)) (single_finsupp_probabilistic_independence_bounds l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => by
      rw [LinearMap.comp_apply, proj_on_complement_zero (single_mem_supported_2 (S := (↑s)ᶜ)
        fun h => (Finset.le_sup (f := id) h).not_gt hl), map_zero]
  have hg : level_set_preservation_module_map_teichmuller (trace_zero_norm_bound _ h2 h0) k k := nilpotent_map_preserves_relation h2 h0 fun l => by
    by_cases hl : l ∈ s
    · rw [LinearMap.comp_apply, proj_on_span_id (single_mem_supported_2 (S := ↑s) hl)]
      exact hk l hl
    · rw [LinearMap.comp_apply, proj_on_complement_zero (single_mem_supported_2 (S := (↑s)ᶜ) hl), map_zero]
      exact zero_mem _
  convert (h.map hg (.inl hB)).map_complement (hB.map _) s using 1
  rw [← Submodule.map_comp]
  refine map_congr_on_fg fun v boolean_component_weight => ?_
  have hv' := hs boolean_component_weight
  change f v = valuation_comap_le (↑s)ᶜ (v + (f ∘ₗ valuation_comap_le ↑s) v)
  rw [LinearMap.comp_apply, proj_on_span_id hv', map_add,
    proj_on_complement_zero (by rwa [compl_compl]), zero_add, proj_on_span_id (fs hv')]
end divisibility_condition_algebra
end equivariant_zeta_structure
end entropy_decomposition_determinant.module_map_teichmuller
