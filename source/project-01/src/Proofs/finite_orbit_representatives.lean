import Proofs.definable_valuation_fields
import Proofs.galois_matrix_finite_reduction
set_option autoImplicit false

namespace derivation_frame_existence
open MvPolynomial galois_matrix_integrality

theorem finite_orbit_representatives_from_identities_and_gap : subst_operational_identities → adelic_transcendence_setup → finite_stabilizer_homogeneous → finite_orbit_representatives := by
  intro pointwise_subset_of_family_eq sh rat_seq_from_element n d K Ω _ _ _ _ _ T 𝓕 d3 sum_is_type_fn param_power h1 h2
  rcases 𝓕.eq_empty_or_nonempty with rfl | ⟨F₀, m₀⟩
  · exact ⟨∅, subset_rfl, Set.finite_empty, fun _ m => m.elim⟩
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have term_mul := fun F => (pointwise_subset_of_family_eq n Ω F).2.1
  have gt_implies_trivial_gt : ∀ F ∈ 𝓕, ∀ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) → ramification_condition_ramification_uniformization O (map (algebraMap K Ω) F) := fun F m O o => by
    obtain ⟨G, e, s⟩ := (h1 F m).2 (O.comap (algebraMap K Ω)) o
    refine ⟨_, ?_, ((pointwise_subset_of_family_eq n _ G).2.2.2.2.2.1 O (((algebraMap K Ω).comp (O.comap (algebraMap K Ω)).subtype).codRestrict O fun x => x.2)).2.2.2.2 s⟩
    rw [← e, map_map, map_map]
    rfl
  obtain ⟨E, hE⟩ : ∃ E, E = map (algebraMap K Ω) F₀ := ⟨_, rfl⟩
  have hm : E.IsHomogeneous d := hE ▸ (h1 F₀ m₀).1.map _
  have term_inv : ∀ g h : GL (Fin n) Ω, subst g.val E = subst h.val E → subst (g * h⁻¹).val E = E := fun g h e => by
    rw [Units.val_mul, ← term_mul, e, term_mul, Units.mul_inv, (pointwise_subset_of_family_eq n Ω E).1]
  let A : Subgroup (GL (Fin n) Ω) := .ofDiv {g | subst g.val E = E} ⟨1, (pointwise_subset_of_family_eq n Ω E).1⟩ fun g a h b => term_inv g h (Eq.trans a (Eq.symm b))
  have : Finite A := by
    obtain ⟨G, e, s⟩ := gt_implies_trivial_gt F₀ m₀ ⊤ fun _ _ => trivial
    exact rat_seq_from_element n d Ω E d3 hm (by rw [hE, ← e]; exact ((pointwise_subset_of_family_eq n _ G).2.2.2.2.2.1 Ω _).2.2.2.2 s)
  choose! g hg using h2 F₀ m₀
  have fx : ∀ (σ : Ω ≃ₐ[K] Ω) (F : MvPolynomial (Fin n) K), map (σ : Ω →+* Ω) (map (algebraMap K Ω) F) = map (algebraMap K Ω) F := fun σ F =>
    (map_map _ _ F).trans (congrArg (fun f => map f F) (RingHom.ext σ.commutes))
  have c : ∀ F ∈ 𝓕, ∀ σ : Ω ≃ₐ[K] Ω, map_subst_x σ (g F) * (g F)⁻¹ ∈ A := fun F m σ => term_inv _ _ (by
    have := ((pointwise_subset_of_family_eq n Ω E).2.2.2.2.2.1 Ω (σ : Ω →+* Ω)).1 (g F).val
    rw [hE, fx, ← hg F m, fx] at this
    rw [hE, ← hg F m]
    exact this.symm)
  obtain ⟨M, _, hM⟩ := sum_is_type_fn Ω (insert (Nat.card A : K)⁻¹ T) (Nat.card A) (param_power.insert _)
  obtain ⟨s, l, f, q⟩ := fin 𝓕 g c M fun F m i j => hM _ (degree_2 (c F m) i j) fun O o σ t => by
    have o' := fun t u => o t (Set.mem_insert_of_mem _ u)
    have u := o _ (Set.mem_insert _ _)
    rw [map_inv₀, map_natCast] at u
    exact galois_fixed_matrix_entries O (c F m σ) u (sh n d Ω O _ (g F) d3 ((h1 F₀ m₀).1.map _) (gt_implies_trivial_gt F₀ m₀ O o') (hg F m ▸ gt_implies_trivial_gt F m O o')) t i j
  refine ⟨s, l, f, fun F m => (q F m).imp fun F₁ r => ⟨r.1, r.2.imp fun γ e => map_injective _ (algebraMap K Ω).injective ?_⟩⟩
  rw [((pointwise_subset_of_family_eq n K F₁).2.2.2.2.2.1 Ω (algebraMap K Ω)).1, hg F m, hg F₁ (l r.1), term_mul, e]
end derivation_frame_existence
