module

public import Proofs.over_predicate_closure
public import Proofs.level_set_module_maps

@[expose] public section

open Filter Finsupp
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ}

abbrev supported_submodule_module_map_teichmuller (p m : ℕ) (S : Set ℕ) : cost_structure p m := Finsupp.supported _ _ S

theorem mem_supported_iff {S : Set ℕ} {v : localization_at_prime_derivation_existence_localization p m} : v ∈ supported_submodule_module_map_teichmuller p m S ↔ ∀ l, l ∉ S → v l = 0 := Finsupp.mem_supported' _ _

theorem single_mem_supported_2 {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) ∈ supported_submodule_module_map_teichmuller p m S :=
  Finsupp.single_mem_supported _ _ h

theorem supported_mono_module_map_teichmuller {S T : Set ℕ} (h : S ⊆ T) : supported_submodule_module_map_teichmuller p m S ≤ supported_submodule_module_map_teichmuller p m T := Finsupp.supported_mono h

theorem supported_map_le {S : Set ℕ} {f : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m} {N : cost_structure p m}
    (h : ∀ l ∈ S, f (single_finsupp_probabilistic_independence_bounds l) ∈ N) : (supported_submodule_module_map_teichmuller p m S).map f ≤ N := by
  rw [supported_submodule_module_map_teichmuller, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

theorem map_congr_on_submodule {B : cost_structure p m} {f g : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m} (h : ∀ v ∈ B, f v = g v) :
    B.map f = B.map g :=
  SetLike.coe_injective (Set.image_congr h)

theorem fg_submodule_bounded_by_supported {B : cost_structure p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ supported_submodule_module_map_teichmuller p m s := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v fatou_component => ?_⟩
  exact (Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Finsupp.support fatou_component))

theorem finsupp_agree_on_finset (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def finset_membership_weight (S : Set ℕ) [DecidablePred (· ∈ S)] : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem filter_supported_apply (S : Set ℕ) [DecidablePred (· ∈ S)] (v : localization_at_prime_derivation_existence_localization p m) (l : ℕ) :
    finset_membership_weight S v l = if l ∈ S then v l else 0 := rfl

theorem filter_supported_id_on_mem {S : Set ℕ} [DecidablePred (· ∈ S)] {v : localization_at_prime_derivation_existence_localization p m} (h : v ∈ supported_submodule_module_map_teichmuller p m S) : finset_membership_weight S v = v := by
  ext l
  rw [filter_supported_apply]
  split_ifs with hl
  · rfl
  · exact (mem_supported_iff.1 h l hl).symm

theorem zero_on_complement {S : Set ℕ} [DecidablePred (· ∈ S)] {v : localization_at_prime_derivation_existence_localization p m} (h : v ∈ supported_submodule_module_map_teichmuller p m Sᶜ) : finset_membership_weight S v = 0 := by
  ext l
  rw [filter_supported_apply]
  split_ifs with hl
  · exact mem_supported_iff.1 h l (not_not.2 hl)
  · rfl

theorem eq_if (a : ℕ) (v : localization_at_prime_derivation_existence_localization p m) (l : ℕ) : alg_closed_preservation a v l = if l = a then 0 else v l := by
  by_cases h : l = a <;> simp [alg_closed_preservation, h]

def nilpotent_linear_map_to_equiv (φ : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m) (h2 : ∀ v, φ (φ v) = 0) (h0 : ∀ᶠ l in atTop, φ (single_finsupp_probabilistic_independence_bounds l) = 0) :
    transfer_structure_congruence p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change single_finsupp_probabilistic_independence_bounds l + φ (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds l
      rw [hl, add_zero]⟩

theorem nilpotent_map_preserves {φ : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (single_finsupp_probabilistic_independence_bounds l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (single_finsupp_probabilistic_independence_bounds l) ∈ level_set_submodule p m k (k l)) :
    level_set_preservation_module_map_teichmuller (nilpotent_linear_map_to_equiv φ h2 h0) k k := by
  intro c
  have hφ : ∀ v ∈ level_set_submodule p m k c, φ v ∈ level_set_submodule p m k c := fun v fatou_component =>
    supported_map_le (S := {l | k l = c}) (fun l (hl : k l = c) => hl ▸ hk l) ⟨v, fatou_component, rfl⟩
  refine le_antisymm ?_ fun v fatou_component => ⟨v - φ v, sub_mem fatou_component (hφ v fatou_component), ?_⟩
  · rintro _ ⟨v, fatou_component, rfl⟩
    exact add_mem fatou_component (hφ v fatou_component)
  · exact (nilpotent_linear_map_to_equiv φ h2 h0).1.apply_symm_apply v

variable [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (alg_closure p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

theorem fg_submodule_of_le_fg {N N' : cost_structure p m} (h : N'.FG) (le : N ≤ N') : N.FG := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact h.of_le le

namespace equivariant_zeta_structure
namespace divisibility_condition_algebra
variable {k k' : ℕ →₀ ℤ} {B : cost_structure p m}

theorem congr (hB : B.FG) (e : B ≤ supported_submodule_module_map_teichmuller p m {l | k l = k' l}) (h : X.divisibility_condition_algebra k B) : X.divisibility_condition_algebra k' B := by
  have h0 : X.divisibility_condition_algebra (k' - k) B := divisibility_condition_intro (.inl hB) <| ghost_component_bound_of_le (c := 0) <|
    e.trans <| supported_mono_module_map_teichmuller fun l (hl : k l = k' l) => show (k' - k) l = 0 by simp [hl]
  simpa using h.add h0

theorem power_product_in (hB : B.FG) (h : X.divisibility_condition_algebra k B) (s : Finset ℕ) : X.divisibility_condition_algebra k (B.map (finset_membership_weight (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : (finset_membership_weight (↑(∅ : Finset ℕ))ᶜ : localization_at_prime_derivation_existence_localization p m →ₗ[_] _) = LinearMap.id := by
      ext1 v; ext1; ext l; simp [filter_supported_apply]
    rwa [this, Submodule.map_id]
  | insert a s _ ih =>
    have e : (finset_membership_weight (↑(insert a s))ᶜ : localization_at_prime_derivation_existence_localization p m →ₗ[_] _) = alg_closed_preservation a ∘ₗ finset_membership_weight (↑s)ᶜ := by
      refine LinearMap.ext fun v => Finsupp.ext fun l => ?_
      by_cases hl : l = a <;> simp [filter_supported_apply, eq_if, hl]
    rw [e, Submodule.map_comp]
    refine (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_
    rintro _ ⟨v, -, rfl⟩
    refine mem_supported_iff.2 fun l hl => ?_
    by_cases hla : l = a
    · simp [eq_if, hla]
    · exact absurd (Finsupp.erase_ne hla) hl

theorem step_indicator_diff_orthogonal_pair_lattice_steps (hB : B.FG) (h : X.divisibility_condition_algebra k B) (s : Finset ℕ) : X.divisibility_condition_algebra k (B ⊓ supported_submodule_module_map_teichmuller p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa [supported_submodule_module_map_teichmuller] using h
  | insert a s _ ih =>
    have e : B ⊓ supported_submodule_module_map_teichmuller p m (↑(insert a s))ᶜ = B ⊓ supported_submodule_module_map_teichmuller p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, mem_supported_iff, hyperbolic_fixed_point, Set.mem_compl_iff, not_not, Finset.mem_coe,
        Finset.forall_mem_insert]
      tauto
    rw [e]
    refine (ih.combine_x (fg_submodule_of_le_fg hB inf_le_left) a).congr (fg_submodule_of_le_fg hB (inf_le_left.trans inf_le_left)) ?_
    rintro v ⟨-, fatou_component⟩
    refine mem_supported_iff.2 fun l hl => ?_
    by_cases hla : l = a
    · exact hla ▸ hyperbolic_fixed_point.1 fatou_component
    · exact absurd (Finsupp.erase_ne hla) hl

theorem map_same_weight (hB : B.FG) {s : Finset ℕ} (hs : B ≤ supported_submodule_module_map_teichmuller p m s) {f : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m}
    (hf : ∀ l ∈ s, f (single_finsupp_probabilistic_independence_bounds l) ∈ supported_submodule_module_map_teichmuller p m (↑s)ᶜ) (hk : ∀ l ∈ s, f (single_finsupp_probabilistic_independence_bounds l) ∈ level_set_submodule p m k (k l)) (h : X.divisibility_condition_algebra k B) :
    X.divisibility_condition_algebra k (B.map f) := by
  set φ : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m := f ∘ₗ finset_membership_weight (↑s) with hφ
  have off : ∀ l, l ∉ s → φ (single_finsupp_probabilistic_independence_bounds l) = 0 := fun l hl => by
    rw [hφ, LinearMap.comp_apply, zero_on_complement (single_mem_supported_2 hl), map_zero]
  have on : ∀ v ∈ supported_submodule_module_map_teichmuller p m s, φ v = f v := fun v fatou_component => by rw [hφ, LinearMap.comp_apply, filter_supported_id_on_mem fatou_component]
  have im : ∀ v, φ v ∈ supported_submodule_module_map_teichmuller p m (↑s)ᶜ := fun v =>
    supported_map_le hf ⟨finset_membership_weight (↑s) v, mem_supported_iff.2 fun l hl => by rw [filter_supported_apply, ite_eq_right hl], rfl⟩
  have h2 : ∀ v, φ (φ v) = 0 := fun v => by
    rw [hφ, LinearMap.comp_apply, zero_on_complement (im v), map_zero]
  have h0 : ∀ᶠ l in atTop, φ (single_finsupp_probabilistic_independence_bounds l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => off l fun hs => (Finset.le_sup (f := id) hs).not_gt hl
  have hk' : ∀ l, φ (single_finsupp_probabilistic_independence_bounds l) ∈ level_set_submodule p m k (k l) := fun l => by
    by_cases hl : l ∈ s
    · exact on _ (single_mem_supported_2 hl) ▸ hk l hl
    · exact off l hl ▸ zero_mem _
  have key : X.divisibility_condition_algebra k ((B.map (LinearMap.id + φ)).map (finset_membership_weight (↑s)ᶜ)) :=
    (h.map (nilpotent_map_preserves h2 h0 hk') (.inl hB)).power_product_in (hB.map _) s
  rw [← Submodule.map_comp] at key
  refine map_congr_on_submodule (fun v fatou_component => ?_) ▸ key
  change finset_membership_weight (↑s)ᶜ (v + φ v) = f v
  rw [map_add, filter_supported_id_on_mem (im v), zero_on_complement (by simpa using hs fatou_component), zero_add, on v (hs fatou_component)]
end divisibility_condition_algebra
end equivariant_zeta_structure
end entropy_decomposition_determinant.module_map_teichmuller
