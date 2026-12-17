module

public import Proofs.supported_finsupp_span

@[expose] public section

open Filter Finsupp
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ}

abbrev project_all (p m : ℕ) (r : ℕ → ℕ) : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m := Finsupp.lmapDomain _ _ r

theorem shift_map_single_index (r : ℕ → ℕ) (l : ℕ) : project_all p m r (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (r l) :=
  Finsupp.mapDomain_single

theorem shift_map_composition_module_map_teichmuller (r r' : ℕ → ℕ) : project_all p m r ∘ₗ project_all p m r' = project_all p m (r ∘ r') :=
  (Finsupp.lmapDomain_comp _ _ r' r).symm

theorem shift_map_left_inverse {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) :
    project_all p m r ∘ₗ project_all p m r' = LinearMap.id := by
  rw [shift_map_composition_module_map_teichmuller, show r ∘ r' = id from funext h]
  exact Finsupp.lmapDomain_id _ _

theorem map_preserves_support_bound {B : theta_function_properties_trace_identities_and_valuation_bounds p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ supported_submodule_module_map_teichmuller p m S)
    (h : ∀ l ∈ S, r l ∈ T) : B.map (project_all p m r) ≤ supported_submodule_module_map_teichmuller p m T :=
  (Submodule.map_mono hB).trans (span_map_le fun l hl => by rw [shift_map_single_index]; exact single_mem_supported_2 (h l hl))

theorem bounded_by_univ_support (B : theta_function_properties_trace_identities_and_valuation_bounds p m) : B ≤ supported_submodule_module_map_teichmuller p m Set.univ :=
  fun _ _ => mem_support_iff_vanishes_outside.2 fun _ h => (h trivial).elim

theorem support_mem_inter_iff {S T : Set ℕ} {v : localization_at_prime_derivation_existence_localization p m} :
    v ∈ supported_submodule_module_map_teichmuller p m (S ∩ T) ↔ v ∈ supported_submodule_module_map_teichmuller p m S ∧ v ∈ supported_submodule_module_map_teichmuller p m T := by
  rw [supported_submodule_module_map_teichmuller, Finsupp.supported_inter, Submodule.mem_inf]

private theorem support_bound_union_trans {B : theta_function_properties_trace_identities_and_valuation_bounds p m} {S T U : Set ℕ} (hS : B ≤ supported_submodule_module_map_teichmuller p m S) (hT : B ≤ supported_submodule_module_map_teichmuller p m T)
    (h : ∀ l, l ∈ S → l ∈ T → l ∈ U) : B ≤ supported_submodule_module_map_teichmuller p m U :=
  fun _ boolean_component_weight => span_mono_2 (fun l hl => h l hl.1 hl.2) (support_mem_inter_iff.2 ⟨hS boolean_component_weight, hT boolean_component_weight⟩)

def orthogonal_idempotent_decomposition_spectral_decomposition_core (f : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (single_finsupp_probabilistic_independence_bounds l) ∈ supported_submodule_module_map_teichmuller p m {l' | w' l' = w l}

theorem reindexing_map_conjugates_coefficients {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : orthogonal_idempotent_decomposition_spectral_decomposition_core (project_all p m r) w w' :=
  fun l => by rw [shift_map_single_index]; exact single_mem_supported_2 (h l)

theorem orthogonal_idempotent_decomposition_spectral_decomposition_core.sub_2 {f g : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m} {w w' : ℕ → ℤ} (hf : orthogonal_idempotent_decomposition_spectral_decomposition_core f w w')
    (hg : orthogonal_idempotent_decomposition_spectral_decomposition_core g w w') : orthogonal_idempotent_decomposition_spectral_decomposition_core (f - g) w w' :=
  fun l => by rw [LinearMap.sub_apply]; exact sub_mem (hf l) (hg l)

theorem orthogonal_idempotent_decomposition_spectral_decomposition_core.smul {f : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m} {w w' : ℕ → ℤ} (hf : orthogonal_idempotent_decomposition_spectral_decomposition_core f w w')
    (c : ZMod (p ^ (m + 1))) : orthogonal_idempotent_decomposition_spectral_decomposition_core (c • f) w w' :=
  fun l => by rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

namespace equivariant_zeta_structure
variable (X) in
def SubmoduleExpression (w : ℕ → ℤ) (B : theta_function_properties_trace_identities_and_valuation_bounds p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ supported_submodule_module_map_teichmuller p m {l | k l = w l} → X.divisibility_condition_algebra k B

namespace SubmoduleExpression
variable {w w' : ℕ → ℤ} {B B' : theta_function_properties_trace_identities_and_valuation_bounds p m} {f : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m}

theorem of_exists_and_bound {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ supported_submodule_module_map_teichmuller p m {l | k l = w l}) (h : X.divisibility_condition_algebra k B) :
    X.SubmoduleExpression w B :=
  ⟨hB, fun _ e' => h.congr hB <|
    support_bound_union_trans e e' fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂.symm⟩

private theorem trivial_support_bound (k : ℕ →₀ ℤ) (B : theta_function_properties_trace_identities_and_valuation_bounds p m) : B ≤ supported_submodule_module_map_teichmuller p m {l | k l = k l} :=
  (bounded_by_univ_support B).trans (span_mono_2 fun _ _ => rfl)

theorem k_condition_implies_w_condition {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.divisibility_condition_algebra k B) : X.SubmoduleExpression k B := of_exists_and_bound hB (trivial_support_bound k B) h

theorem w_condition_implies_k_condition {k : ℕ →₀ ℤ} (h : X.SubmoduleExpression k B) : X.divisibility_condition_algebra k B := h.2 k (trivial_support_bound k B)

theorem congr (h : X.SubmoduleExpression w B) (e : B ≤ supported_submodule_module_map_teichmuller p m {l | w l = w' l}) : X.SubmoduleExpression w' B :=
  ⟨h.1, fun _ e' => h.2 _ <|
    support_bound_union_trans e' e fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂.symm⟩

theorem of_constant_weight (hB : B.FG) {c : ℤ} (e : B ≤ supported_submodule_module_map_teichmuller p m {l | w l = c}) : X.SubmoduleExpression w B :=
  ⟨hB, fun k e' => divisibility_condition_algebra.divisibility_condition_intro (.inl hB) <| bounded_by_delta_implies_property (c := c) <|
    support_bound_union_trans (U := {l | k l = c}) e' e fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂⟩

theorem bot_2 : X.SubmoduleExpression w ⊥ := of_constant_weight Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.SubmoduleExpression w B) (h' : X.SubmoduleExpression w' B) : X.SubmoduleExpression (w + w') B := by
  refine ⟨h.1, fun k eval_poly_mv_at => ?_⟩
  obtain ⟨s, hs⟩ := fg_bounded_by_span_finset h.1
  obtain ⟨k₁, hk₁⟩ := finsupp_agree_on_finset s w
  have h₂ := h'.2 (k - k₁) <| support_bound_union_trans hs eval_poly_mv_at fun l hl (e : k l = (w + w') l) => by
    simp [hk₁ l hl, e]
  simpa using (h.2 k₁ (hs.trans (span_mono_2 hk₁))).add h₂

theorem predicate_monotone_in_radius_v2 (h : X.SubmoduleExpression w B) (T : Set ℕ) : X.SubmoduleExpression w (B ⊓ supported_submodule_module_map_teichmuller p m T) := by
  classical
  refine ⟨fg_of_le_fg h.1 inf_le_left, fun k eval_poly_mv_at => ?_⟩
  obtain ⟨s, hs⟩ := fg_bounded_by_span_finset h.1
  obtain ⟨k₁, hk₁⟩ := finsupp_agree_on_finset s w
  have hc := (h.2 k₁ (hs.trans (span_mono_2 hk₁))).predicate_monotone_in_radius_v2 h.1 (s.filter (· ∉ T))
  have e : B ⊓ supported_submodule_module_map_teichmuller p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ supported_submodule_module_map_teichmuller p m T := by
    ext v
    simp only [Submodule.mem_inf, and_congr_right_iff, mem_support_iff_vanishes_outside]
    refine fun boolean_component_weight => ⟨fun H l hl => ?_, fun H l hl => H l fun hT => hl fun hF =>
      (Finset.mem_filter.1 hF).2 hT⟩
    by_cases hls : l ∈ s
    · exact H l fun hc => hc (Finset.mem_filter.2 ⟨hls, hl⟩)
    · exact mem_support_iff_vanishes_outside.1 (hs boolean_component_weight) l hls
  rw [e] at hc
  exact hc.congr (fg_of_le_fg h.1 inf_le_left) <| support_bound_union_trans (inf_le_left.trans hs) eval_poly_mv_at
    fun l hl (e : k l = w l) => (hk₁ l hl).trans e.symm

theorem map_finset (h : X.SubmoduleExpression w B) {s t : Finset ℕ} (hs : B ≤ supported_submodule_module_map_teichmuller p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (single_finsupp_probabilistic_independence_bounds l) ∈ supported_submodule_module_map_teichmuller p m (t ∩ {l' | w' l' = w l})) : X.SubmoduleExpression w' (B.map f) := by
  classical
  obtain ⟨k, hk⟩ := finsupp_agree_on_finset (s ∪ t) fun l => if l ∈ s then w l else w' l
  have homomorphism_lift_via_surjection : ∀ l ∈ s, k l = w l := fun l hl => by simp [hk l (Finset.mem_union_left t hl), hl]
  have theorem_implies : ∀ l ∈ t, k l = w' l := fun l hl => by
    simp [hk l (Finset.mem_union_right s hl), Finset.disjoint_right.1 d hl]
  have hft : ∀ l ∈ s, f (single_finsupp_probabilistic_independence_bounds l) ∈ supported_submodule_module_map_teichmuller p m t := fun l hl => span_mono_2 Set.inter_subset_left (hf l hl)
  refine of_exists_and_bound (h.1.map f) ((Submodule.map_mono hs).trans (span_map_le fun l hl =>
    span_mono_2 theorem_implies (hft l hl))) (divisibility_condition_algebra.map_finite h.1 hs
    (fun l hl => span_mono_2 (Finset.disjoint_right.1 d) (hft l hl))
    (fun l hl => span_mono_2 (fun x (hx : x ∈ (↑t : Set ℕ) ∩ {l' | w' l' = w l}) =>
      show k x = k l from (theorem_implies x hx.1).trans ((hx.2 : w' x = w l).trans (homomorphism_lift_via_surjection l hl).symm)) (hf l hl))
    (h.2 k (hs.trans (span_mono_2 homomorphism_lift_via_surjection))))

theorem map (h : X.SubmoduleExpression w B) (hf : orthogonal_idempotent_decomposition_spectral_decomposition_core f w w') : X.SubmoduleExpression w' (B.map f) := by
  obtain ⟨s, hs⟩ := fg_bounded_by_span_finset h.1
  set T := s.biUnion fun l => (f (single_finsupp_probabilistic_independence_bounds l)).support
  set N := (s ∪ T).sup id + 1
  have lt : ∀ x ∈ s ∪ T, x < N := fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  have h₁ := h.map_finset (f := project_all p m (· + N)) (w' := fun l => w (l - N)) (t := s.image (· + N)) hs
    (Finset.disjoint_left.2 fun x hx hx' => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      have := lt _ (Finset.mem_union_left T hx); omega)
    fun l hl => by
      rw [shift_map_single_index]
      exact single_mem_supported_2 ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ := h₁.map_finset (f := f ∘ₗ project_all p m (· - N)) (w' := w') (s := s.image (· + N)) (t := T)
    (map_preserves_support_bound hs fun l hl => Finset.mem_image_of_mem _ hl)
    (Finset.disjoint_left.2 fun x hx h_prod_ne_zero => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have := lt _ (Finset.mem_union_right s h_prod_ne_zero); omega)
    fun l hl => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hl
      rw [LinearMap.comp_apply, shift_map_single_index, Nat.add_sub_cancel]
      exact support_mem_inter_iff.2 ⟨(Finsupp.mem_supported _ _).2 fun x hx =>
        Finset.mem_biUnion.2 ⟨y, hy, hx⟩, hf y⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc,
    shift_map_left_inverse (r := (· - N)) (r' := (· + N)) fun l => Nat.add_sub_cancel l N,
    LinearMap.comp_id] at h₂

theorem height_sup_le_bounded_arithmetic_instances_3 (h : X.SubmoduleExpression w B) (h' : X.SubmoduleExpression w B') : X.SubmoduleExpression w (B ⊔ B') := by
  have g₀ := h.map (reindexing_map_conjugates_coefficients (r := (2 * ·)) (w' := fun l => w (l / 2)) fun l =>
    congrArg w (by omega))
  have g₁ := h'.map (reindexing_map_conjugates_coefficients (r := (2 * · + 1)) (w' := fun l => w (l / 2)) fun l =>
    congrArg w (by omega))
  have d : Disjoint (B.map (project_all p m (2 * ·))) (B'.map (project_all p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported ((Set.disjoint_left (s := Set.range (2 * ·))
      (t := Set.range (2 * · + 1))).2 fun _ ⟨i, hi⟩ ⟨j, hj⟩ => by dsimp only at hi hj; omega)).mono
      (map_preserves_support_bound (bounded_by_univ_support B) fun l _ => Set.mem_range_self l)
      (map_preserves_support_bound (bounded_by_univ_support B') fun l _ => Set.mem_range_self l)
  have g : X.SubmoduleExpression (fun l => w (l / 2)) (B.map (project_all p m (2 * ·)) ⊔ B'.map (project_all p m (2 * · + 1))) :=
    ⟨g₀.1.sup g₁.1, fun k eval_poly_mv_at => (g₀.2 k (le_sup_left.trans eval_poly_mv_at)).height_sup_le_bounded_arithmetic_instances_3 (.inl g₀.1) (.inl g₁.1) d
      (g₁.2 k (le_sup_right.trans eval_poly_mv_at))⟩
  have := g.map (f := project_all p m (· / 2)) (w' := w) (reindexing_map_conjugates_coefficients fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp,
    shift_map_left_inverse (r := (· / 2)) (r' := (2 * ·)) fun _ => by omega,
    shift_map_left_inverse (r := (· / 2)) (r' := (2 * · + 1)) fun _ => by omega,
    Submodule.map_id, Submodule.map_id] at this

theorem finset_mem (s : Finset ℕ) : X.SubmoduleExpression w (supported_submodule_module_map_teichmuller p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [supported_submodule_module_map_teichmuller] using (bot_2 : X.SubmoduleExpression w ⊥)
  | insert a s _ ih =>
    rw [supported_submodule_module_map_teichmuller, Finset.coe_insert, Finsupp.supported_eq_span_single, Set.image_insert_eq,
      Submodule.span_insert, ← Finsupp.supported_eq_span_single]
    exact (of_constant_weight (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (single_mem_supported_2 rfl))).height_sup_le_bounded_arithmetic_instances_3 ih
end SubmoduleExpression
end equivariant_zeta_structure
end entropy_decomposition_determinant.module_map_teichmuller
