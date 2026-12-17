module

public import Proofs.dual_module_eventually_fixing

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem linear_map_eq_on_basis_elements {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : finsupp_zmod_p p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

theorem coeff_zero_outside_range_of_embedding (φ : monic_homogeneous_degree_condition p) {n : ℕ} (h : n ∉ Set.range ι) : comap_domain_linear ι φ (e p n) = 0 := by
  have : Finsupp.lcomapDomain (M := ZMod p) (R := ZMod p) ι ι.injective (e p n) = 0 := by
    ext m
    exact Finsupp.single_eq_of_ne fun e => h ⟨m, e⟩
  rw [comap_domain_linear, LinearMap.comp_apply, this, map_zero]

theorem coeff_zero_disjoint_embeddings (h : Disjoint (Set.range ι) (Set.range ι')) (φ : monic_homogeneous_degree_condition p) (v : finsupp_zmod_p p) :
    comap_domain_linear ι φ (lmap_domain_finsupp ι' v) = 0 :=
  LinearMap.congr_fun (f := comap_domain_linear ι φ ∘ₗ lmap_domain_finsupp ι') (g := 0) (linear_map_eq_on_basis_elements fun n => by
    rw [LinearMap.comp_apply, embed_shift_commutes]
    exact coeff_zero_outside_range_of_embedding φ (Set.disjoint_right.1 h ⟨n, rfl⟩)) v

theorem embedding_preserves_nonzero_shifted_map_pairing_identities_2 {v : finsupp_zmod_p p} (h : v ≠ 0) : lmap_domain_finsupp ι v ≠ 0 := fun e => h (embed_injective_probabilistic_independence_bounds ι (e.trans (map_zero _).symm))

theorem fixing_implies_fixes_embedding_image {g : eventually_basis_fixing_subgroup p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n)) (v : finsupp_zmod_p p) : g.1 (lmap_domain_finsupp ι v) = lmap_domain_finsupp ι v :=
  LinearMap.congr_fun (f := g.1.toLinearMap ∘ₗ lmap_domain_finsupp ι) (g := lmap_domain_finsupp ι) (linear_map_eq_on_basis_elements fun n => by simpa using h n) v

def equivariance_condition_scaled_gamma_and_measure_construction (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (lmap_domain_finsupp (t l) v) = lmap_domain_finsupp (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev eventually_proj_converges (t : L → ℕ ↪ ℕ) : Prop := Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem height_equality_existence {t : L → ℕ ↪ ℕ} (ht : eventually_proj_converges t) (s : Finset L) : ∃ δ : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p, equivariance_condition_scaled_gamma_and_measure_construction t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun _ _ => rfl⟩⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ⟩ := ih
    have ne : ∀ l ∈ s, a ≠ l := fun l hl e => ha (e ▸ hl)
    have new : ∀ g v, (δ g).1 (lmap_domain_finsupp (t a) v) = lmap_domain_finsupp (t a) v := fun g => fixing_implies_fixes_embedding_image fun n =>
      (hδ g).2 _ fun l hl => Set.disjoint_left.1 (ht (ne l hl)) ⟨n, rfl⟩
    have project_from_sum : ∀ g, ∀ l ∈ s, ∀ v, (reindex_hom_x p (t a) g).1 (lmap_domain_finsupp (t l) v) = lmap_domain_finsupp (t l) v := fun g l hl => fixing_implies_fixes_embedding_image fun n =>
      reindex_hom_fixes_outside_range _ g (Set.disjoint_right.1 (ht (ne l hl)) ⟨n, rfl⟩)
    have comm : ∀ g h, Commute (reindex_hom_x p (t a) g) (δ h) := fun g h =>
      Subtype.ext (LinearEquiv.toLinearMap_injective (linear_map_eq_on_basis_elements fun n => by
        change (reindex_hom_x p (t a) g).1 ((δ h).1 _) = (δ h).1 ((reindex_hom_x p (t a) g).1 _)
        by_cases h₁ : n ∈ Set.range (t a)
        · obtain ⟨m, rfl⟩ := h₁
          rw [← embed_shift_commutes, new, reindex_hom_intertwines_embed, new]
        by_cases h₂ : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := h₂
          rw [← embed_shift_commutes, (hδ h).1 l hl, project_from_sum g l hl, project_from_sum g l hl, (hδ h).1 l hl]
        · have := (hδ h).2 n (by simpa using h₂)
          rw [this, reindex_hom_fixes_outside_range _ g h₁, this]))
    refine ⟨MonoidHom.mk' (fun g => reindex_hom_x p (t a) g * δ g) fun g h => ?_, fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · rw [map_mul, map_mul, (comm h g).mul_mul_mul_comm]
    · change (reindex_hom_x p (t a) g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [new, reindex_hom_intertwines_embed]
      · rw [(hδ g).1 l hl, project_from_sum g l hl]
    · change (reindex_hom_x p (t a) g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl), reindex_hom_fixes_outside_range _ g (hn a (Finset.mem_insert_self a s))]

theorem equivariance_condition_scaled_gamma_and_measure_construction.finite_support_shift [Fintype L] {t : L → ℕ ↪ ℕ} (ht : eventually_proj_converges t) {δ : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p} (h : equivariance_condition_scaled_gamma_and_measure_construction t Finset.univ δ)
    (g : eventually_basis_fixing_subgroup p) (l : L) (φ : monic_homogeneous_degree_condition p) : finite_support_shift (δ g) (comap_domain_linear (t l) φ) = comap_domain_linear (t l) (finite_support_shift g φ) := linear_map_eq_on_basis_elements fun n => by
  have inv : ∀ v, (δ g).1.symm v = (δ g⁻¹).1 v := fun v => by rw [map_inv]; rfl
  change comap_domain_linear (t l) φ ((δ g).1.symm _) = _
  rw [inv]
  by_cases h₁ : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := h₁
    rw [← embed_shift_commutes, (h g⁻¹).1 l' (Finset.mem_univ _)]
    rcases eq_or_ne l l' with rfl | ne
    · rw [restrict_embed_inverse, restrict_embed_inverse]; rfl
    · rw [coeff_zero_disjoint_embeddings (ht ne), coeff_zero_disjoint_embeddings (ht ne)]
  · rw [(h g⁻¹).2 n fun l' _ h' => h₁ ⟨l', h'⟩, coeff_zero_outside_range_of_embedding _ fun h' => h₁ ⟨l, h'⟩,
      coeff_zero_outside_range_of_embedding _ fun h' => h₁ ⟨l, h'⟩]

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
