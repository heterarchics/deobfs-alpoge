import Proofs.galois_stabilizer
import Proofs.finite_set_ring_automorphism
import Proofs.coprime_multiple_divisibility
import Proofs.exponential_lattice_decomp
import Proofs.finite_complement_subgroup
import Proofs.torsion_element_exists
import Proofs.galois_lift_torsion

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K M : intermediate_field_Q_galois_stabilizer_arithmetic} {A B C : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A}

theorem exists_level_fixing_finite_set [NumberField K] (Y : Finset algebraic_closure_Q_galois_stabilizer_arithmetic) :
    ∃ m, ∀ g : stabilizer_of_intermediate_field K, exists_large_prime_power_condition m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := finite_set_outside_subgroup (N := (galois_stabilizer_arithmetic.stabilizer_of_fixed_point (Y : Set algebraic_closure_Q_galois_stabilizer_arithmetic)).comap (stabilizer_of_intermediate_field K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : rule_entry K => (nonempty_kz_exponential_property w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : padic_data (padic_norm_roots_of_unity.height_one_ideal (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) := ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).divisibility_iff_dvd _).1 ((E.divisibility_iff_dvd p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem abelian_module_periodicity_structure.mapped_sub (h : abelian_module_periodicity_structure A X π) (σ : stabilizer_of_intermediate_field K) (a) : ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := torsion_element_exists h a
  obtain ⟨a', e⟩ := h.surjective_cover (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem abelian_module_periodicity_structure.computable_binary_composition_computable_function_closure_5 (h : abelian_module_periodicity_structure A X π) {j : ℕ} {P : kz_exponential_property.main_structure_unitary_approximation_setup A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.surjective_cover P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem abelian_module_periodicity_structure.galois_fixes_torsion_at_high_level_galois_lattice_torsion [NumberField K] [NumberField M] (h : abelian_module_periodicity_structure A X π) : ∃ m, ∀ σ : stabilizer_of_intermediate_field K, exists_large_prime_power_condition m σ.1 →
    ∀ (j : ℕ) (P : kz_exponential_property.main_structure_unitary_approximation_setup A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := galois_stabilizer_arithmetic.main_structure_unitary_approximation_setup.multivariate_polynomial_ideal_generation M
  obtain ⟨m₁, h₁⟩ := exists_level_fixing_finite_set (K := K) S
  obtain ⟨m₂, h₂⟩ := X.mollified_convolution_smooth_mollification.galois_fixes_torsion_at_high_level_galois_lattice_torsion
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := group_action_lifting.T.coprime_power_divisibility.color_indicator (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.computable_binary_composition_computable_function_closure_5 p
  let D : kz_exponential_property.main_structure_unitary_approximation_setup A →+ kz_exponential_property.main_structure_unitary_approximation_setup A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine divisibility_implies_annihilation π D hc d (divisibility_existence (by positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.mapped_sub σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : stabilizer_of_intermediate_field M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (property_downward_closed_galois_stabilizer_arithmetic i (le_max_left ..)))⟩, rfl⟩
  have u := h.over_morphism_from_ring_hom γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ property_downward_closed_galois_stabilizer_arithmetic i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end lattice_reindexing_linear_maps.galois_lattice_torsion

end
