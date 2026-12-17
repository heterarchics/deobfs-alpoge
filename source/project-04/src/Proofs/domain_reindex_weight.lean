module

public import Proofs.supported_submodule_finsupp

@[expose] public section

open Filter Finsupp
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ}

abbrev multi_poly_index_map (p m : ℕ) (r : ℕ → ℕ) : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m := Finsupp.lmapDomain _ _ r

theorem domain_reindex_on_basis (r : ℕ → ℕ) (l : ℕ) : multi_poly_index_map p m r (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (r l) := Finsupp.mapDomain_single

theorem domain_reindex_comp (r r' : ℕ → ℕ) : multi_poly_index_map p m r ∘ₗ multi_poly_index_map p m r' = multi_poly_index_map p m (r ∘ r') := (Finsupp.lmapDomain_comp _ _ _ _).symm

theorem domain_reindex_inverse {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) : multi_poly_index_map p m r ∘ₗ multi_poly_index_map p m r' = LinearMap.id := by
  rw [domain_reindex_comp, show r ∘ r' = id from funext h, multi_poly_index_map, Finsupp.lmapDomain_id]

theorem reindex_maps_support_bound {B : cost_structure p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ supported_submodule_module_map_teichmuller p m S) (h : ∀ l ∈ S, r l ∈ T) :
    B.map (multi_poly_index_map p m r) ≤ supported_submodule_module_map_teichmuller p m T :=
  (Submodule.map_mono hB).trans (supported_map_le fun l hl => domain_reindex_on_basis r l ▸ single_mem_supported_2 (h l hl))

theorem support_le_univ (B : cost_structure p m) : B ≤ supported_submodule_module_map_teichmuller p m Set.univ := fun _ _ => mem_supported_iff.2 fun _ h => absurd trivial h

theorem support_inter_iff {S T : Set ℕ} {v : localization_at_prime_derivation_existence_localization p m} : v ∈ supported_submodule_module_map_teichmuller p m (S ∩ T) ↔ v ∈ supported_submodule_module_map_teichmuller p m S ∧ v ∈ supported_submodule_module_map_teichmuller p m T := by
  rw [supported_submodule_module_map_teichmuller, Finsupp.supported_inter, Submodule.mem_inf]

def orthogonal_idempotent_decomposition_unitary_approximation_setup (f : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (single_finsupp_probabilistic_independence_bounds l) ∈ supported_submodule_module_map_teichmuller p m {l' | w' l' = w l}

theorem reindex_preserves_weight {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : orthogonal_idempotent_decomposition_unitary_approximation_setup (multi_poly_index_map p m r) w w' :=
  fun l => domain_reindex_on_basis (p := p) (m := m) r l ▸ single_mem_supported_2 (h l)

theorem orthogonal_idempotent_decomposition_unitary_approximation_setup.sub_2 {f g : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m} {w w' : ℕ → ℤ} (hf : orthogonal_idempotent_decomposition_unitary_approximation_setup f w w') (hg : orthogonal_idempotent_decomposition_unitary_approximation_setup g w w') :
    orthogonal_idempotent_decomposition_unitary_approximation_setup (f - g) w w' := fun l => sub_mem (hf l) (hg l)

theorem orthogonal_idempotent_decomposition_unitary_approximation_setup.smul {f : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m} {w w' : ℕ → ℤ} (hf : orthogonal_idempotent_decomposition_unitary_approximation_setup f w w')
    (c : ZMod (p ^ (m + 1))) : orthogonal_idempotent_decomposition_unitary_approximation_setup (c • f) w w' := fun l => Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (alg_closure p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

namespace equivariant_zeta_structure
variable (X) in
def SubmoduleExpression (w : ℕ → ℤ) (B : cost_structure p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ supported_submodule_module_map_teichmuller p m {l | k l = w l} → X.divisibility_condition_algebra k B

namespace SubmoduleExpression
variable {w w' : ℕ → ℤ} {B B' : cost_structure p m} {f : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m}

theorem of_fintype_sum {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ supported_submodule_module_map_teichmuller p m {l | k l = w l}) (h : X.divisibility_condition_algebra k B) : X.SubmoduleExpression w B :=
  ⟨hB, fun _ e' => h.congr hB fun _ fatou_component =>
    supported_mono_module_map_teichmuller (fun _ hl => hl.1.trans hl.2.symm) (support_inter_iff.2 ⟨e fatou_component, e' fatou_component⟩)⟩

theorem weight_diagonalizable_of_aux {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.divisibility_condition_algebra k B) : X.SubmoduleExpression k B :=
  of_fintype_sum hB (fun _ _ => mem_supported_iff.2 fun _ hl => absurd rfl hl) h

theorem weight_diagonalizable_elim {k : ℕ →₀ ℤ} (h : X.SubmoduleExpression k B) : X.divisibility_condition_algebra k B := h.2 k fun _ _ => mem_supported_iff.2 fun _ hl => absurd rfl hl

theorem congr (h : X.SubmoduleExpression w B) (e : B ≤ supported_submodule_module_map_teichmuller p m {l | w l = w' l}) : X.SubmoduleExpression w' B :=
  ⟨h.1, fun k e' => h.2 k fun _ fatou_component =>
    supported_mono_module_map_teichmuller (fun _ hl => hl.1.trans hl.2.symm) (support_inter_iff.2 ⟨e' fatou_component, e fatou_component⟩)⟩

theorem of_level_set_bound (hB : B.FG) {c : ℤ} (e : B ≤ supported_submodule_module_map_teichmuller p m {l | w l = c}) : X.SubmoduleExpression w B :=
  ⟨hB, fun _ e' => .divisibility_condition_intro (.inl hB) <| ghost_component_bound_of_le (c := c) fun _ fatou_component =>
    supported_mono_module_map_teichmuller (fun _ hl => hl.1.trans hl.2) (support_inter_iff.2 ⟨e' fatou_component, e fatou_component⟩)⟩

theorem app_bot : X.SubmoduleExpression w ⊥ := of_level_set_bound Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.SubmoduleExpression w B) (h' : X.SubmoduleExpression w' B) : X.SubmoduleExpression (w + w') B := by
  obtain ⟨s, hs⟩ := fg_submodule_bounded_by_supported h.1
  obtain ⟨k, hk⟩ := finsupp_agree_on_finset s w
  obtain ⟨k', hk'⟩ := finsupp_agree_on_finset s w'
  refine of_fintype_sum h.1 (hs.trans (supported_mono_module_map_teichmuller fun l hl => ?_))
    ((h.2 k (hs.trans (supported_mono_module_map_teichmuller hk))).add (h'.2 k' (hs.trans (supported_mono_module_map_teichmuller hk'))))
  exact congrArg₂ (· + ·) (hk l hl) (hk' l hl)

theorem step_indicator_diff_orthogonal_pair_lattice_steps (h : X.SubmoduleExpression w B) (T : Set ℕ) : X.SubmoduleExpression w (B ⊓ supported_submodule_module_map_teichmuller p m T) := by
  classical
  obtain ⟨s, hs⟩ := fg_submodule_bounded_by_supported h.1
  obtain ⟨k, hk⟩ := finsupp_agree_on_finset s w
  have e : B ⊓ supported_submodule_module_map_teichmuller p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ supported_submodule_module_map_teichmuller p m T := by
    refine le_antisymm (fun v fatou_component => ⟨fatou_component.1, ?_⟩) (inf_le_inf_left _ (supported_mono_module_map_teichmuller fun l hl => by simp [hl]))
    refine supported_mono_module_map_teichmuller (fun l hl => ?_) (support_inter_iff.2 ⟨hs fatou_component.1, fatou_component.2⟩)
    by_contra hT
    exact hl.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hl.1, hT⟩))
  exact of_fintype_sum (fg_submodule_of_le_fg h.1 inf_le_left) (inf_le_left.trans (hs.trans (supported_mono_module_map_teichmuller hk)))
    (e ▸ (h.2 k (hs.trans (supported_mono_module_map_teichmuller hk))).step_indicator_diff_orthogonal_pair_lattice_steps h.1 _)

theorem map_same_weight (h : X.SubmoduleExpression w B) {s t : Finset ℕ} (hs : B ≤ supported_submodule_module_map_teichmuller p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (single_finsupp_probabilistic_independence_bounds l) ∈ supported_submodule_module_map_teichmuller p m (t ∩ {l' | w l' = w l})) : X.SubmoduleExpression w (B.map f) := by
  obtain ⟨k, hk⟩ := finsupp_agree_on_finset (s ∪ t) w
  have homomorphism_lift_via_surjection : ∀ l ∈ s, k l = w l := fun l hl => hk l (Finset.mem_union_left _ hl)
  have theorem_implies : ∀ l ∈ t, k l = w l := fun l hl => hk l (Finset.mem_union_right _ hl)
  refine of_fintype_sum (h.1.map f) ((Submodule.map_mono hs).trans (supported_map_le fun l hl => ?_))
    (divisibility_condition_algebra.map_same_weight h.1 hs (fun l hl => ?_) (fun l hl => ?_) (h.2 k (hs.trans (supported_mono_module_map_teichmuller homomorphism_lift_via_surjection))))
  · exact supported_mono_module_map_teichmuller (fun l' hl' => theorem_implies l' hl'.1) (hf l hl)
  · exact supported_mono_module_map_teichmuller (fun l' hl' => Finset.disjoint_right.1 d hl'.1) (hf l hl)
  · exact supported_mono_module_map_teichmuller (fun l' hl' => (theorem_implies l' hl'.1).trans (hl'.2.trans (homomorphism_lift_via_surjection l hl).symm)) (hf l hl)

theorem map_other_weight (h : X.SubmoduleExpression w B) {s t : Finset ℕ} (hs : B ≤ supported_submodule_module_map_teichmuller p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (single_finsupp_probabilistic_independence_bounds l) ∈ supported_submodule_module_map_teichmuller p m (t ∩ {l' | w' l' = w l})) : X.SubmoduleExpression w' (B.map f) := by
  have h₁ : X.SubmoduleExpression (fun l => if l ∈ s then w l else w' l) B :=
    h.congr (hs.trans (supported_mono_module_map_teichmuller fun l (hl : l ∈ s) => (ite_eq_left hl).symm))
  have off : ∀ l ∈ t, (if l ∈ s then w l else w' l) = w' l := fun l hl => ite_eq_right (Finset.disjoint_right.1 d hl)
  refine (h₁.map_same_weight hs d fun l hl => supported_mono_module_map_teichmuller ?_ (hf l hl)).congr ?_
  · exact fun l' hl' => ⟨hl'.1, (off l' hl'.1).trans (hl'.2.trans (ite_eq_left hl).symm)⟩
  · exact (Submodule.map_mono hs).trans (supported_map_le fun l hl => supported_mono_module_map_teichmuller (fun l' hl' => off l' hl'.1) (hf l hl))

theorem map (h : X.SubmoduleExpression w B) (hf : orthogonal_idempotent_decomposition_unitary_approximation_setup f w w') : X.SubmoduleExpression w' (B.map f) := by
  obtain ⟨s, hs⟩ := fg_submodule_bounded_by_supported h.1
  set t := s.biUnion fun l => (f (single_finsupp_probabilistic_independence_bounds l)).support
  set N := (s ∪ t).sup id + 1
  have lt : ∀ l ∈ s ∪ t, l < N := fun l hl => Nat.lt_succ_of_le (Finset.le_sup (f := id) hl)
  have d : ∀ u ⊆ s ∪ t, Disjoint u (s.image (· + N)) := fun u hu => Finset.disjoint_left.2 fun l hl hl' => by
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hl'
    exact absurd (lt _ (hu hl)) (by omega)
  have h₁ : X.SubmoduleExpression (fun l => w (l - N)) (B.map (multi_poly_index_map p m (· + N))) :=
    h.map_other_weight hs (d s Finset.subset_union_left) fun l hl => domain_reindex_on_basis (p := p) (m := m) (· + N) l ▸
      single_mem_supported_2 ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ : X.SubmoduleExpression w' ((B.map (multi_poly_index_map p m (· + N))).map (f ∘ₗ multi_poly_index_map p m (· - N))) := by
    refine h₁.map_other_weight (s := s.image (· + N)) (reindex_maps_support_bound hs fun l hl => Finset.mem_image_of_mem (· + N) hl)
      (d t Finset.subset_union_right).symm fun l hl => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl
    rw [LinearMap.comp_apply, domain_reindex_on_basis, Nat.add_sub_cancel]
    exact support_inter_iff.2 ⟨(Finsupp.mem_supported _ _).2
      (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun l => (f (single_finsupp_probabilistic_independence_bounds l)).support) ha)), hf a⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc, domain_reindex_inverse (fun l => Nat.add_sub_cancel l N),
    LinearMap.comp_id] at h₂

theorem sup_disjoint_x (h : X.SubmoduleExpression w B) (h' : X.SubmoduleExpression w B') (d : Disjoint B B') : X.SubmoduleExpression w (B ⊔ B') :=
  ⟨h.1.sup h'.1, fun k e => divisibility_condition_algebra.sup_2 (.inl h.1) (.inl h'.1) d (h.2 k (le_sup_left.trans e))
    (h'.2 k (le_sup_right.trans e))⟩

theorem sup_2 (h : X.SubmoduleExpression w B) (h' : X.SubmoduleExpression w B') : X.SubmoduleExpression w (B ⊔ B') := by
  have e₀ : ∀ l, 2 * l / 2 = l := fun l => by omega
  have e₁ : ∀ l, (2 * l + 1) / 2 = l := fun l => by omega
  have h₀ : X.SubmoduleExpression (fun l => w (l / 2)) (B.map (multi_poly_index_map p m (2 * ·))) := h.map (reindex_preserves_weight fun l => by rw [e₀])
  have h₁ : X.SubmoduleExpression (fun l => w (l / 2)) (B'.map (multi_poly_index_map p m (2 * · + 1))) := h'.map (reindex_preserves_weight fun l => by rw [e₁])
  have d : Disjoint (B.map (multi_poly_index_map p m (2 * ·))) (B'.map (multi_poly_index_map p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported (s := {l | l % 2 = 0}) (t := {l | l % 2 = 1})
      (Set.disjoint_left.2 fun l (a : l % 2 = 0) (b : l % 2 = 1) => by omega)).mono
      (reindex_maps_support_bound (support_le_univ B) fun l _ => show 2 * l % 2 = 0 by omega)
      (reindex_maps_support_bound (support_le_univ B') fun l _ => show (2 * l + 1) % 2 = 1 by omega)
  have key := (h₀.sup_disjoint_x h₁ d).map (w' := w) (reindex_preserves_weight (r := (· / 2)) fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, domain_reindex_inverse e₀, domain_reindex_inverse e₁,
    Submodule.map_id, Submodule.map_id] at key

theorem principal_finset (s : Finset ℕ) : X.SubmoduleExpression w (supported_submodule_module_map_teichmuller p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [supported_submodule_module_map_teichmuller] using app_bot
  | insert a s _ ih =>
    have e : supported_submodule_module_map_teichmuller p m (insert a s : Finset ℕ) = span_of_images (single_finsupp_probabilistic_independence_bounds a) ⊔ supported_submodule_module_map_teichmuller p m s := by
      rw [supported_submodule_module_map_teichmuller, supported_submodule_module_map_teichmuller, Finset.coe_insert, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
        Set.image_insert_eq, Submodule.span_insert]
    rw [e]
    exact (of_level_set_bound (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (single_mem_supported_2 rfl))).sup_2 ih
end SubmoduleExpression
end equivariant_zeta_structure
end entropy_decomposition_determinant.module_map_teichmuller
