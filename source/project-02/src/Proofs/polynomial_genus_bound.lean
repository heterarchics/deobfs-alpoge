module
public import Proofs.transcendence_jacobian_criterion

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.transcendence_data_diophantine_approximation_framework_2
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field
open Fintype (card)

namespace genus_preservation_and_variable_construction

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {α : Type} {P : MvPolynomial α ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem height_rename_injective_number_field_approximation_and_witt_vectors {g : ℕ} {α β : Type} {f : α → β} (hf : Function.Injective f) {P : MvPolynomial α ℤ}
    (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem property_preserved_under_index_equiv {g : ℕ} {τ τ' K : Type} [CommRing K] {y : τ → K} {y' : τ' → K} {x : K}
    (e : τ' ≃ τ) (hy : ∀ p, y' p = y (e p)) (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g y' x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  have hinj : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, ?_, height_rename_injective_number_field_approximation_and_witt_vectors hinj hb, ?_⟩
  · exact fun h => hH (rename_injective _ hinj (by rw [h, map_zero]))
  · rw [aeval_rename]
    convert hz using 3
    funext o
    cases o with
    | none => rfl
    | some t => simp [hy]

def sum_elim_to {σ : Type} (ν : Type) (S : galois_descent_data_galois_descent_heights σ) : S.U ⊕ S.T → field_variable_set ν S :=
  Sum.elim (fun u => ⟨.inl u, Finset.inl_mem_disjSum.2 u.2⟩)
    fun t => ⟨.inr (.inl t), Finset.inr_mem_disjSum.2 (Finset.mem_map_of_mem _ t.2)⟩

theorem sum_elim_to_bijective {σ : Type} (ν : Type) (S : galois_descent_data_galois_descent_heights σ) : Function.Bijective (sum_elim_to ν S) := by
  constructor
  · refine Function.Injective.of_comp (f := Subtype.val) ?_
    have complex_sign_to_zmod2 : Subtype.val ∘ sum_elim_to ν S = Sum.map Subtype.val (Sum.inl ∘ Subtype.val) := by
      funext p
      rcases p with p | p <;> rfl
    rw [complex_sign_to_zmod2]
    exact Sum.map_injective.2 ⟨Subtype.val_injective, Sum.inl_injective.comp Subtype.val_injective⟩
  · rintro ⟨x, hx⟩
    rcases Finset.mem_disjSum.1 hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨.inl ⟨a, ha⟩, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hb
      exact ⟨.inr ⟨t, ht⟩, rfl⟩

theorem degree_g_preserved_under_construction {g : ℕ} {σ ν : Type} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {S : galois_descent_data_galois_descent_heights σ}
    (hρ : ∀ i, bounded_height_number_field_structure g (ρ i)) (hS : S.has_nat_size g) (i : S.γ ⊕ (σ ⊕ ν)) : bounded_height_number_field_structure g (field_variable_rename_map ρ S i) := by
  rcases i with j | i | k
  · exact height_rename_injective_number_field_approximation_and_witt_vectors Sum.inl_injective (hS.2.1 j)
  · refine height_rename_injective_number_field_approximation_and_witt_vectors ?_ (hS.2.2 i)
    rintro (a | a) (b | b) h <;> simp_all
  · exact height_rename_injective_number_field_approximation_and_witt_vectors Sum.inr_injective (hρ k)

end genus_preservation_and_variable_construction

open genus_preservation_and_variable_construction in
theorem field_degree_bound_transcendence_transcendence_criterion_and_jacobian_2 : field_degree_bound_transcendence_transcendence_criterion_and_jacobian_3 := by
  intro G hG g σ ν K _ _ _ _ _ _ ρ S w hcard hρ hS monic_power_data split_factor
  refine ⟨fun j => ?_, fun l => ?_⟩
  · exact hG (2 * g) S.γ K S.U S.H (w ∘ .inl) (by have := hS.1; omega)
      (fun j _ => poly_degree_monotone_algebraic_independence_bounding (by omega) (hS.2.1 j)) split_factor j
  · have hsize := hG (2 * g) (S.γ ⊕ (σ ⊕ ν)) K (field_variable_set ν S) (field_variable_rename_map ρ S) w
      (by rw [Fintype.card_sum]; have := hS.1; omega)
      (fun i _ => poly_degree_monotone_algebraic_independence_bounding (by omega) (degree_g_preserved_under_construction hρ hS i)) monic_power_data l
    refine property_preserved_under_index_equiv (Equiv.ofBijective _ (sum_elim_to_bijective ν S)) ?_ hsize
    rintro (p | p) <;> rfl

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.transcendence_data_diophantine_approximation_framework_2
