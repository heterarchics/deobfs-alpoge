import Proofs.lie_algebra_chevalley_basis
import Proofs.lie_algebra_commutator_bounds
import Proofs.lie_subalgebra_weight_data
import Proofs.m_classification_level_zero
import Proofs.lie_adjoint_nilpotent_trichotomy

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.LT.R
open Matrix almost_complex_lattice_automorphic.Lie LieAlgebra Finset

theorem e6_e7_root_system_realization : universal_frame_implication fun {_ _ _ H r} b => Is b.A CartanMatrix.E₆ ∨ Is b.A CartanMatrix.E₇ → ∃ (κ : Type) (_ : Fintype κ)
    (R : triangular_group_structure H (Fin r) κ) (g d : ℤ), root_system_parameters R.ω g d ∧ (r = 6 ∧ g = 24 ∧ d = 16 ∨ r = 7 ∧ g = 36 ∧ d = 27) ∧
      ∀ 𝔲, ∀ μ ∈ onepoint_image_finset_probabilistic_independence_bounds b 𝔲, μ ∈ R.T 𝔲 ∧ decision_tree_structure R.ω μ := fun 𝔤 _ _ _ _ H r b ty => by
  obtain ⟨κ, _, B, w, W⟩ := exists_weight_data b
  obtain ⟨R, rfl, va⟩ := lie_algebra_basis_extension b B W.span_covers_top W.tor W.inj (fun i => W.ex (basis_vector_is_reduced i)) (base_supp_preimage_exists b) fun _ => W.is_lift_unique
  have is : ∀ {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L g}, Is b.A M → Mᵀ = M → root_system_properties_root_system_killing_form M L g d →
      g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133 → root_system_parameters R.ω g d ∧ r = n := fun {_ _ M _ _} ⟨e, q⟩ s t c => by
    have q' : b.A = M.submatrix e e := (reindex e e).eq_symm_apply.2 q
    obtain ⟨N, fin_sum_inclusion⟩ := exists_positive_definite_form (base_supp_surjective b) (by rw [q']; exact congrArg (submatrix · e e) s)
    exact ⟨exponential_map_on_endomorphisms (ρ := local_solution_data_group_action_analytic_solution b.A) t e (by rw [← q']; exact ⟨fin_sum_inclusion.eval_shift_hom.two, fin_sum_inclusion.pos, ⟨fin_sum_inclusion.is_root_implies_self_pairing_two, fin_sum_inclusion.unit_dot_product_implies_local_solution_data⟩⟩)
      (by rw [← q']; exact fun P a c v => reduced_by_induction a c) W.scaling_factor_existence (fun _ => W.ex) W.inj
      (W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))) c, Fin.equiv_iff_eq.1 ⟨e⟩⟩
  have z_j_not_in_T : ∀ 𝔲, ∀ μ ∈ onepoint_image_finset_probabilistic_independence_bounds b 𝔲, μ ∈ R.T 𝔲 ∧ decision_tree_structure R.ω μ := fun 𝔲 μ ⟨m, z, a, p⟩ =>
    ⟨show R.int_weight_to_lie μ ∈ 𝔲 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ μ fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero
      ((b.baseSupp_apply_smul_e i _).trans ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1, (rho_bounded_iff_weight_bounded W.scaling_factor_existence fun _ => W.ex).2 m⟩
  rcases ty with q | q
  · have := is q (by decide) e6_root_system_verified.1 (.inl ⟨rfl, rfl, by rw [e6_root_system_verified.2]⟩)
    exact ⟨κ, _, R, _, _, this.1, .inl ⟨this.2, rfl, rfl⟩, z_j_not_in_T⟩
  have := is q (by decide) e7_root_system_verified.1 (.inr ⟨rfl, rfl, by rw [e7_root_system_verified.2]⟩)
  exact ⟨κ, _, R, _, _, this.1, .inr ⟨this.2, rfl, rfl⟩, z_j_not_in_T⟩
theorem killing_form_nilpotent_trichotomy_root_system_killing_form : lie_adjoint_and_bilinear_forms.killing_form_nilpotent_trichotomy_lie_adjoint_and_bilinear_forms := fun 𝔤 _ _ _ _ H r b ty _ a _ c =>
  let ⟨_, _, _, _, _, E, _⟩ := e6_e7_root_system_realization 𝔤 H r b ty; weight_equiv_negation E a c
theorem chain_of_implications_quadratic_bound : lie_adjoint_and_bilinear_forms.ring_closure_property := fun 𝔤 _ _ _ _ H r b 𝔲 ty red _ ⟨μ, m, m0⟩ nm => by
  obtain ⟨κ, _, R, g, d, E, num, z_j_not_in_T⟩ := e6_e7_root_system_realization 𝔤 H r b ty
  have sc : ∀ z ∈ 𝔲, (∀ x ∈ 𝔲 ⊓ H, ⁅x, z⁆ = 0) → z ∈ H := fun z a c => red.2.1 z a fun y k => by rw [← lie_skew, c y k, neg_zero]
  obtain ⟨n, ⟨b'⟩⟩ := ext_galois_basis (R := R) red.1 sc
  obtain ⟨s, l⟩ := sym red.1 sc E nm b'
  refine (lt_or_ge _ _).imp (submodule_inclusion_by_bracket_conditions red.1 sc E nm b') fun l' => ?_
  simp only [Fintype.card_fin] at l l'
  have k : ∀ {j} {X : Matrix (Fin (j + 1)) (Fin (j + 1)) ℤ}, Is b'.A X → (n = j + 1 → Xᵀ = X → bounded_commutator_data X g d) → _ := fun ⟨e, q⟩ t =>
    exists_cartan_element_for_element red.1 sc E nm (lie_basis_reindex b' e.symm) (q ▸ t (Fin.equiv_iff_eq.1 ⟨e⟩) (q ▸ congrArg (submatrix · e.symm e.symm) s) :)
      ⟨(z_j_not_in_T 𝔲 μ m).1, (z_j_not_in_T 𝔲 μ m).2, m0⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ : j = 4 ∧ g = 24 ∧ d = 16 ∨ j = 5 ∧ g = 24 ∧ d = 16 ∨
    j = 5 ∧ g = 36 ∧ d = 27 ∨ j = 6 ∧ g = 36 ∧ d = 27 := by omega
  all_goals
    rcases root_system_classification_holds _ b'.A (base_supp_surjective b') with q | q | q | ⟨-, q⟩ | q | q | q | q | q <;> refine k q fun o s => ?_ <;>
      first | omega | exact absurd s (by decide) | skip
  exacts [A5_24_16_property, D5_24_16_property, A6_24_16_and_36_27_property.1, D6_24_16_and_36_27_property.1, E6_24_16_and_36_27_property.1, A6_24_16_and_36_27_property.2, D6_24_16_and_36_27_property.2, E6_24_16_and_36_27_property.2, A7_36_27_property, d7_bounded_commutator_data_36_27, e7_bounded_commutator_data_36_27]

end almost_complex_lattice_automorphic.LT.R
