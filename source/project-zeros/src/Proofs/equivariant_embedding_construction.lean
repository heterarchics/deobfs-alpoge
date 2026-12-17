module

public import Proofs.eventually_fixed_dual_module

@[expose] public section

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction

variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem linear_map_eq_on_basis_scaled_gamma_and_measure_construction {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : finsupp_zmod_p p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem coeff_zero_outside_range_scaled_gamma_and_measure_construction (φ : witt_vector_height_bounds p) {x : finsupp_zmod_p p} (hx : ∀ m, x (ι m) = 0) : comap_domain_linear ι φ x = 0 :=
  (congrArg φ
    (Finsupp.ext hx : Finsupp.lcomapDomain (R := ZMod p) (M := ZMod p) ι ι.injective x = 0)).trans
    (map_zero φ)

theorem coeff_basis_outside_range (φ : witt_vector_height_bounds p) {n : ℕ} (h : n ∉ Set.range ι) : comap_domain_linear ι φ (e p n) = 0 :=
  coeff_zero_outside_range_scaled_gamma_and_measure_construction φ fun m => by simp [e, show n ≠ ι m from fun k => h ⟨m, k.symm⟩]

theorem coeff_disjoint_embedding_zero (h : Disjoint (Set.range ι) (Set.range ι')) (φ : witt_vector_height_bounds p) (v : finsupp_zmod_p p) :
    comap_domain_linear ι φ (lmap_domain_finsupp ι' v) = 0 :=
  coeff_zero_outside_range_scaled_gamma_and_measure_construction φ fun m => Finsupp.mapDomain_of_notMem_range _ _ (Set.disjoint_left.1 h ⟨m, rfl⟩)

theorem embedding_nonzero_scaled_gamma_and_measure_construction {v : finsupp_zmod_p p} (h : v ≠ 0) : lmap_domain_finsupp ι v ≠ 0 := fun h0 =>
  h (Finsupp.mapDomain_injective ι.injective (h0.trans Finsupp.mapDomain_zero.symm))

theorem embedding_fixed_by_group {g : eventually_basis_fixing_subgroup p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n))
    (v : finsupp_zmod_p p) : g.1 (lmap_domain_finsupp ι v) = lmap_domain_finsupp ι v :=
  LinearMap.congr_fun (linear_map_eq_on_basis_scaled_gamma_and_measure_construction (f := g.1.toLinearMap ∘ₗ lmap_domain_finsupp ι) (g := lmap_domain_finsupp ι) fun n => by
    simp [embed_shift_commutes, h]) v

def equivariance_condition_scaled_gamma_and_measure_construction (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (lmap_domain_finsupp (t l) v) = lmap_domain_finsupp (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev approximable_by_cones (t : L → ℕ ↪ ℕ) : Prop :=
  Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem decomposition_below_low {t : L → ℕ ↪ ℕ} (ht : approximable_by_cones t) (s : Finset L) :
    ∃ δ : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p, equivariance_condition_scaled_gamma_and_measure_construction t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun n _ => rfl⟩⟩
  | insert a s over_preserves_membership ih =>
    obtain ⟨δ, hδ⟩ := ih
    obtain ⟨ρ, hρ⟩ := exists_restriction_homomorphism (p := p) (t a)
    have delta_pow_ne_zero : ∀ g v, (δ g).1 (lmap_domain_finsupp (t a) v) = lmap_domain_finsupp (t a) v := fun g =>
      embedding_fixed_by_group fun k => (hδ g).2 _ fun l hl =>
        Set.disjoint_right.1 (ht (ne_of_mem_of_not_mem hl over_preserves_membership)) ⟨k, rfl⟩
    have rho_witness : ∀ g, ∀ l ∈ s, ∀ v, (ρ g).1 (lmap_domain_finsupp (t l) v) = lmap_domain_finsupp (t l) v := fun g l hl =>
      embedding_fixed_by_group fun k => (hρ g).2 _ (Set.disjoint_left.1 (ht (ne_of_mem_of_not_mem hl over_preserves_membership)) ⟨k, rfl⟩)
    have hcomm : ∀ g h, ρ h * δ g = δ g * ρ h := by
      intro g h
      refine Subtype.ext (LinearEquiv.toLinearMap_injective (linear_map_eq_on_basis_scaled_gamma_and_measure_construction fun n => ?_))
      change (ρ h).1 ((δ g).1 _) = (δ g).1 ((ρ h).1 _)
      by_cases hna : n ∈ Set.range (t a)
      · obtain ⟨m, rfl⟩ := hna
        rw [← embed_shift_commutes, delta_pow_ne_zero, (hρ h).1, delta_pow_ne_zero]
      · by_cases hns : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := hns
          rw [(hρ h).2 _ hna, ← embed_shift_commutes, (hδ g).1 l hl, rho_witness h l hl]
        · push Not at hns
          rw [(hδ g).2 _ hns, (hρ h).2 _ hna, (hδ g).2 _ hns]
    refine ⟨{ toFun := fun g => ρ g * δ g, map_one' := by simp, map_mul' := fun g h => ?_ },
      fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · simp only [map_mul, mul_assoc, ← mul_assoc (ρ h), hcomm g h]
    · change (ρ g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [delta_pow_ne_zero, (hρ g).1]
      · rw [(hδ g).1 l hl, rho_witness g l hl]
    · change (ρ g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl),
        (hρ g).2 n (hn a (Finset.mem_insert_self a s))]

theorem equivariance_condition_scaled_gamma_and_measure_construction.twist_by_subgroup_element [Fintype L] {t : L → ℕ ↪ ℕ} (ht : approximable_by_cones t) {δ : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p}
    (h : equivariance_condition_scaled_gamma_and_measure_construction t Finset.univ δ)
    (g : eventually_basis_fixing_subgroup p) (l : L) (φ : witt_vector_height_bounds p) : twist_by_subgroup_element (δ g) (comap_domain_linear (t l) φ) = comap_domain_linear (t l) (twist_by_subgroup_element g φ) := by
  refine linear_map_eq_on_basis_scaled_gamma_and_measure_construction fun n => ?_
  show comap_domain_linear (t l) φ ((δ g)⁻¹.1 (e p n)) = comap_domain_linear (t l) (entropy_decomposition_determinant.probabilistic_independence_bounds.twist_by_subgroup_element g φ) (e p n)
  rw [← map_inv]
  by_cases hb : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := hb
    rw [← embed_shift_commutes, (h g⁻¹).1 l' (Finset.mem_univ l')]
    by_cases hl : l = l'
    · subst hl; rw [restrict_embed_inverse, restrict_embed_inverse]; rfl
    · rw [coeff_disjoint_embedding_zero (ht hl), coeff_disjoint_embedding_zero (ht hl)]
  · push Not at hb
    rw [(h g⁻¹).2 n fun l' _ => hb l']; simp [coeff_basis_outside_range _ (hb l)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
