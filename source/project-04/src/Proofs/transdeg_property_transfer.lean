import Proofs.derivation_approximation
import Proofs.transcendence_basis_embedding
import Proofs.trans_basis_derivations
import Proofs.adjoin_finite_generation_2

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.computable_field_resolution
open IntermediateField Set Filter GT
open derivation_approximation_framework.dvr_transcendence_basis_embedding (basis_repr_decomposition basis_2)
variable {k F L K : Type} [Field k] [CharZero k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]

theorem fin (lifted_char_poly_eval : implies_full_data) (sigma_tendsto_at_top : height_reduction_statement) (field_extension_bound_from_seven_hypotheses : height_property_from_product_bound) [FiniteDimensional k F] [Algebra K L] [IsScalarTower k K L] (f : field_extension_finitely_generated k K) (h : adjoin F (range (algebraMap K L)) = ⊤)
    (e : Algebra.trdeg F L = Algebra.trdeg k K) (g : transcendence_basis_derivation_property F L) : transcendence_basis_derivation_property k K := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨t, b⟩ := basis_repr_decomposition f
  obtain ⟨D, hD, -⟩ := (lifted_char_poly_eval F L g.1 t _ (basis_2 (j := IsScalarTower.toAlgHom k K L) h e b)).1
  obtain ⟨m, m0, a, a0, G⟩ := (sigma_tendsto_at_top F L g.1 t _ D hD t (algebraMap K L ∘ Subtype.val)).1 g
  obtain ⟨al, θ, χ, p, q⟩ := exists_factor_nonzero_map k h
  refine field_extension_bound_from_seven_hypotheses k K L t Empty t (algebraMap K L ∘ Subtype.val) (fun i => (D i).restrictScalars k) Subtype.val m (fun _ => Empty.elim) a ⟨fg_top_transitive g.1, b.algebraMap_comp, hD.dual⟩
    b.isAlgebraic_field al m0 a0 (fun _ => ⟨θ, χ, p, fun O o _ => q O o⟩) fun O o => ?_
  have u : ht (algebraMap K L ∘ Empty.elim) O = 1 := max_eq_left (Finset.sup_le fun i _ => i.elim)
  simp only [u, Finset.prod_const_one, mul_one]
  exact G O ⟨o.1, extend_by_default o.2⟩

theorem algebraic_property_transfer_adjoin_transcendence_transfer (lifted_char_poly_eval : implies_full_data) (sigma_tendsto_at_top : height_reduction_statement) (field_extension_bound_from_seven_hypotheses : height_property_from_product_bound) (height_property_from_independent_set : height_property_from_algebraically_independent_set) (j : K →ₐ[k] L) (main_upper_bound_expression : field_extension_finitely_generated k F) (f : field_extension_finitely_generated k K) (fr : independent_pair_structure F j) (g : transcendence_basis_derivation_property F L) : transcendence_basis_derivation_property k K := by
  obtain ⟨t, b⟩ := basis_repr_decomposition main_upper_bound_expression
  obtain ⟨F₁, n, s, s1, s2, _⟩ := quotient_set_of_family main_upper_bound_expression b
  obtain ⟨u, c⟩ := basis_repr_decomposition f
  obtain ⟨W, j₀, -, a1, a2, a3⟩ := sub_2 j c (basis_2 fr.1 fr.2 c).1 F₁
  have := charZero_of_injective_algebraMap (algebraMap k F₁).injective
  have h : adjoin F (range (algebraMap W L)) = ⊤ := top_le_iff.1 (fr.1.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨j₀ a, a1 a⟩)))
  exact height_property_from_independent_set k F₁ W K j₀ n s s1 s2 f ⟨a2, a3⟩ (fin (k := F₁) (F := F) (L := L) (K := W) lifted_char_poly_eval sigma_tendsto_at_top field_extension_bound_from_seven_hypotheses (finite_gen_transfer_via_alg_hom a2 f) h (fr.2.trans a3.symm) g)

theorem main_result_62 : derivation_approximation_framework.main_implication_chain_derivation_approximation_framework_6 := by
  intro model cert lifted_char_poly_eval sigma_tendsto_at_top field_extension_bound_from_seven_hypotheses height_property_from_independent_set k F L _ _ _ _ _ _ _ _ K _ _ j f fr g
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨u, c⟩ := basis_repr_decomposition f
  have y := basis_2 fr.1 fr.2 c
  obtain ⟨D, hD, -⟩ := (lifted_char_poly_eval F L g.1 u _ y).1
  obtain ⟨M, x, θ, e, N, half_dim_intersection⟩ := model F L g.1 u _ D hD g
  obtain ⟨T, hT⟩ := id f
  obtain ⟨S, s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩ := ((eventually_all.2 fun i => eventually_adjoin_containment k (a := x i) (fr.1.ge trivial)).and ((eventually_adjoin_containment k (a := θ) (fr.1.ge trivial)).and
    (((eventually_all_finset T).2 fun t _ => eventually_adjoin_containment k (a := j t) (half_dim_intersection.top.ge trivial)).and (eventually_span_inequality k half_dim_intersection.cert)))).exists
  have element_of_S_j := adjoin_finset_is_finitely_generated (F := k) S
  generalize adjoin k (S : Set F) = F₀ at s1 s2 main_theorem_chain_2_main_implication_chains main_theorem_chain_3_main_implication_chains element_of_S_j
  obtain ⟨W, j₀, a0, a1, a2, a3⟩ := sub_2 j c y.1 F₀
  obtain ⟨x, rfl⟩ : ∃ x₀ : Fin M → W, W.val ∘ x₀ = x := ⟨fun i => ⟨x i, a0.le (s1 i)⟩, rfl⟩
  obtain ⟨θ, rfl⟩ : ∃ lattice_height_bound : W, lattice_height_bound.1 = θ := ⟨⟨θ, a0.le s2⟩, rfl⟩
  have := charZero_of_injective_algebraMap (algebraMap k F₀).injective
  have y₀ := basis_2 a2 a3 c
  have f₀ := finite_gen_transfer_via_alg_hom a2 f
  obtain ⟨D₀, h₀, -⟩ := (lifted_char_poly_eval F₀ W f₀ u _ y₀).1
  have r := valuation_transcendence_basis.project_2 y₀ h₀.dual (D' := fun a => (D a).restrictScalars F₀) fun a b => (congrArg (D a) (a1 b)).trans (hD.dual a b)
  refine algebraic_property_transfer_adjoin_transcendence_transfer (F := F₀) lifted_char_poly_eval sigma_tendsto_at_top field_extension_bound_from_seven_hypotheses height_property_from_independent_set j₀ element_of_S_j f ⟨a2, a3⟩ (cert F₀ W f₀ u _ D₀ h₀ M x θ e N ⟨fun a h => ?_,
    adjoin_range_eq_top_adjoin_transcendence_transfer W x (a0.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 (gen j hT _ main_theorem_chain_2_main_implication_chains)))), fun z => half_dim_intersection.ne (congrArg Subtype.val z), half_dim_intersection.pos, pull W main_theorem_chain_3_main_implication_chains fun J => ?_⟩).1
  · obtain ⟨i, hi⟩ := half_dim_intersection.mem (a := a.1) (h.imp (congrArg Subtype.val) fun ⟨i, hi⟩ => ⟨i, (a1 _).symm.trans (congrArg Subtype.val hi)⟩)
    exact ⟨i, Subtype.ext hi⟩
  · unfold derivative_matrix_determinant
    rw [AlgHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    cases a with
    | none => rfl
    | some a => exact (r a (x (J b))).symm
end derivation_approximation_framework.computable_field_resolution
