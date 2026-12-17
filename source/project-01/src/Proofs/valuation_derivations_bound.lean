import Proofs.diophantine_axiom_framework
import Proofs.bounded_valuation_determinant

noncomputable section

open MvPolynomial derivation_frame_existence
open derivation_frame_existence.galois_gl_finite_fiber (bounded_by_m ring_hom_commutes_with_det fin2_decompose gl_subalgebra_lifting)

namespace ideal_saturation_main_theorems
namespace galois_gl_finite_fiber
variable {k E : Type} [Field k] [Algebra k ℂ] [Field E] [Algebra k E] {s N n d p : ℕ}

theorem tensor_contraction (tb : d_operator_axioms) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : approximate_eigen_valuation s N A) :
    span_2 f (logHeight_sum_bound d F) = logHeight_sum_bound d (map f F) := by
  obtain ⟨⟨e, -, he⟩, -⟩ := tb s N d
  exact _root_.funext fun β => MvPolynomial.ext _ _ fun α => (coeff_map _ _ _).trans (by rw [he, he, coeff_map])

theorem nondegenerate_locus (pointwise_subset_of_family_eq : polynomial_action_properties) (ib : derivation_coefficient_bound_derivation_frame_existence) {a₀ b₀ : ℕ} {c : ℝ} {θ : V_sum N (index_data_structure s N d)}
    (block_map : admissible_form_structure n d a₀ b₀ c θ) (e : NullstellensatzCertificate s N (N - (n + 1)) d) (l : Fin e.t) (A : Subalgebra k E) [Algebra.FiniteType k A]
    (δ : Fin p → Derivation k E E) (δ' : Fin p → Derivation k A A) (hδ : ∀ i (a : A), (δ' i a : E) = δ i a) (G : approximate_eigen_valuation s N A)
    (hG : support_bounded_by_degree_ideal_saturation_main_theorems d G) (fg_implies_finite_span : homogeneous_effective_property n d a₀ b₀ (logHeight_sum_bound d G)) (G₀ : approximate_eigen_valuation s N E) (e0 : map (A.val : A →+* E) G = G₀)
    (h0 : coefficient_extraction_ring_hom G₀ (e.φ l) ≠ 0) :
    bounded_by_m A (teichmuller_product d θ δ' G) fun O w m => (∀ α, G₀.coeff α ∈ O) → O.valuation (coefficient_extraction_ring_hom G₀ (e.φ l)) = 1 →
      ∃ α : Fin p → tree_node_tree_pullback_submodule s N →₀ ℕ, O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (G₀.coeff (α b))).det ^ m := by
  classical
  obtain ⟨a, a', B, hB⟩ := ib s N n d a₀ b₀ p c θ e block_map
  replace hB := fun φ R => hB k A δ' G φ l R hG fg_implies_finite_span
  replace hG : G.support ⊆ column_degree_d_exponent_finset s N d := hG
  generalize column_degree_d_exponent_finset s N d = S at hB hG
  have ratio_le_sum_cross : coefficient_extraction_ring_hom G₀ (e.φ l) = (coefficient_extraction_ring_hom G (e.φ l) : A) := e0 ▸ ((pointwise_subset_of_family_eq s N A G).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 _
  have hc : ∀ α, G₀.coeff α = (G.coeff α : A) := fun α => e0 ▸ coeff_map _ _ _
  obtain ⟨u, u0, u1⟩ : ∃ u : Option S → A, u none = 1 ∧ ∀ α, u (some α) = G.coeff α :=
    ⟨fun o => o.elim 1 fun α => G.coeff α, rfl, fun _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin p → S) → A, ∀ α, μ α = (Matrix.of fun i j => δ' i (G.coeff (α j).1)).det :=
    ⟨_, fun _ => rfl⟩
  refine ⟨Option S × (Fin p → S), inferInstance, fun x => u x.1 ^ a * μ x.2, coefficient_extraction_ring_hom G (e.φ l) ^ a',
    ⟨pow_ne_zero _ fun h => h0 (by rw [ratio_le_sum_cross, h]; rfl), max B 0, fun φ => ?_⟩, ?_⟩
  · obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun o => ‖φ (u o)‖) Finset.univ_nonempty
    have h1 := hB φ ‖φ (u o)‖ (by simpa [u0] using ho none (Finset.mem_univ _)) (fun α => by
      by_cases h : α ∈ S
      · have := ho (some ⟨α, h⟩) (Finset.mem_univ _)
        rw [u1] at this
        exact this
      · rw [notMem_support_iff.1 fun h' => h (hG h'), map_zero, norm_zero]
        exact norm_nonneg _)
    rw [mul_assoc] at h1
    refine h1.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _))
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun o => ∑ α, ‖φ (u o ^ a * μ α)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ o))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hμ, map_mul, map_pow, norm_mul, norm_pow]
    ring
  · rintro O w m ⟨o, α⟩ h hO h1
    refine ⟨fun b => α b, ?_⟩
    have e1 : (μ α : E) = (Matrix.of fun b a => δ a (G₀.coeff (α b))).det := by
      rw [hμ, ← Matrix.det_transpose (Matrix.of fun b a => δ a (G₀.coeff (α b)))]
      refine (ring_hom_commutes_with_det (A.val : A →+* E) _).trans (congrArg Matrix.det ?_)
      ext i j
      exact (hδ _ _).trans (congrArg (δ i) (hc _).symm)
    have e2 : O.valuation (u o : E) ≤ 1 := (O.valuation_le_one_iff _).2 (by
      cases o with
      | none => rw [u0]; exact O.one_mem
      | some β => rw [u1, ← hc]; exact hO _)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow] at h
    rw [← ratio_le_sum_cross, h1, one_pow, one_pow, mul_one, e1] at h
    exact h.trans (pow_le_pow_left' (mul_le_of_le_one_left' (pow_le_one' e2 a)) m)

end galois_gl_finite_fiber

theorem main_theorem_assembly_derivation_frame_existence : diophantine_full_statement_extends_hypotheses → nullstellensatz_certificates_exist → derivation_frame_existence.derivation_axioms → derivation_frame_existence.filter_structure_shift_lift_convexity → derivation_independence_property → derivation_form_gl_invariance → derivation_coefficient_bound_derivation_frame_existence → exterior_power_derivations →
    derivation_frame_existence.existence_of_good_subalgebras → valuation_bound_with_derivations_derivation_frame_existence → Core := by
  intro full_closure_structure_instance e_anticommutation fourier_transform_sum_a_identity st weight_sum_equals_fderiv_ratio pi ib tuple_x torus_section swap_flag s N n d a₀ b₀ c θ 𝒞 block_map p k E J _ _ _ _ _ τ δ F h hp fg tb hδ hP inj
  classical
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have pointwise_subset_of_family_eq := full_closure_structure_instance.matrix_substitution_polynomial
  obtain ⟨e⟩ := e_anticommutation s N (N - (n + 1)) d
  obtain ⟨hF, fg_implies_finite_span, -⟩ := 𝒞.basic E F hP
  obtain ⟨cl_result, f₇, h₇⟩ := tuple_x s N n d a₀ b₀ p c θ k E F block_map fg_implies_finite_span
  obtain ⟨h_witness_1_2, h_sp_result, h₈⟩ := 𝒞.inj p k E F δ hP fun v Y ratio_le_sum_cross => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    funext b
    have := ap (τ b)
    rw [inj _ Y ratio_le_sum_cross] at this
    simpa [hδ] using this.symm
  obtain ⟨h_closure_instance, h_closure_witness, h₉⟩ := full_closure_structure_instance.prop_finite_descent N n d a₀ b₀ E _ _ fg_implies_finite_span
  choose T f hT' using fun j => full_closure_structure_instance.prop_finite_descent N n d a₀ b₀ E _ _ (𝒞.basic E _ (𝒞.move E F (h j) hP)).2.1
  obtain ⟨q, A', ε, D, z, lc, val_compatibility⟩ := torus_section k E p τ cl_result fg tb f₇
  have ex : ∀ (D : Derivation k E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((fourier_transform_sum_a_identity k E).2.2 E).2 p τ δ tb hδ D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun ν => (lc ν).1.1
  obtain ⟨A, theta_composed_with_alpha, fr, hT, δ', h_delta_prime_bound⟩ := st k E (Fin p) ((⋃ ν, (g ν : Set E)) ∪ (Set.range fun ν => (ε ν)⁻¹) ∪
    (Set.range fun x : Fin q × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪ Set.range τ ∪ F.coeffs ∪
    (Set.range fun x : J × Fin N × Fin N => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ h_witness_1_2 ∪ h_closure_instance ∪ ⋃ j, T j) δ fg
    ((((((((((Set.finite_iUnion fun ν => (g ν).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union F.coeffs.finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      h_sp_result).union h_closure_witness).union (Set.finite_iUnion f))
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, bound_on_bind_one_pow_height_bound_parameters⟩, symplectic_action_implies_matrix_en⟩, height_decrease_and_nor_bound_conclusion⟩, relation_implies_algebraicity_lie_lattice_entry_bounds⟩, roundtrip⟩, t8⟩, t9⟩, t10⟩ := hT
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 theta_composed_with_alpha
  obtain ⟨F', lift_upper_half_plane⟩ := (mem_range_map_iff_coeffs_subset (f := (A.val : A →+* E)) (x := F)).2 fun x hx => ⟨⟨x, height_decrease_and_nor_bound_conclusion hx⟩, rfl⟩
  have hF' : support_bounded_by_degree_ideal_saturation_main_theorems d F' := fun α hα => hF (by
    rwa [← lift_upper_half_plane, support_map_of_injective F' (f := (A.val : A →+* E)) Subtype.val_injective])
  have height_fintype_bind_le : homogeneous_effective_property n d a₀ b₀ (logHeight_sum_bound d F') := h₉ A (A.val : A →+* E) _ Subtype.val_injective (fun x hx => ⟨⟨x, t9 hx⟩, rfl⟩)
    ((galois_gl_finite_fiber.tensor_contraction full_closure_structure_instance.logHeight_sum_bound _ _).trans (congrArg _ lift_upper_half_plane))
  choose h' algebra_extension_property_valuation_approximation_main using fun j => gl_subalgebra_lifting A (h j) (fun a b => relation_implies_algebraicity_lie_lattice_entry_bounds (j, a, b)) fun a b => roundtrip (j, a, b)
  have key : ∀ j : Fin q ⊕ {x : J × Fin e.t // coefficient_extraction_ring_hom (matrix_substitution_polynomial (h x.1).val F) (e.φ x.2) ≠ 0}, bounded_by_m A (teichmuller_product d θ δ' F') (j.elim
      (fun ν O w m => (∀ a ∈ A' ν, a ∈ O) → O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1 →
        O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (z ν b) / z ν b).det ^ m)
      fun x O w m => (∀ α, (matrix_substitution_polynomial (h x.1.1).val F).coeff α ∈ O) → O.valuation (coefficient_extraction_ring_hom (matrix_substitution_polynomial (h x.1.1).val F) (e.φ x.1.2)) = 1 →
        ∃ α : Fin p → tree_node_tree_pullback_submodule s N →₀ ℕ, O.valuation w ≤
          O.valuation (Matrix.of fun b a => δ a ((matrix_substitution_polynomial (h x.1.1).val F).coeff (α b))).det ^ m) := by
    rintro (ν | ⟨⟨j, l⟩, hx⟩)
    · obtain ⟨q', y, B, hy, hB⟩ := h₇ (A' ν) A (ε ν) (D ν) δ' (Matrix.of fun b a => ⟨_, bound_on_bind_one_pow_height_bound_parameters (ν, b, a)⟩) F' (lc ν).1
        (hg ν ▸ Algebra.adjoin_le (t1 ν)) (t2 ν) lift_upper_half_plane fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [h_delta_prime_bound]; rfl)
      have finset_product_norm_ratio : (Matrix.of fun b i => D ν b (z ν i) / z ν i).det =
          ((Matrix.of fun b a => (⟨_, bound_on_bind_one_pow_height_bound_parameters (ν, b, a)⟩ : A)).det : A) * (Matrix.of fun b a => δ a (z ν b) / z ν b).det := by
        rw [← Matrix.det_transpose (Matrix.of fun b a => δ a (z ν b) / z ν b)]
        refine Eq.trans ?_ (congrArg (· * _) (ring_hom_commutes_with_det (A.val : A →+* E) _).symm)
        rw [← Matrix.det_mul]
        congr 1
        ext b i
        rw [Matrix.of_apply, ex, Matrix.mul_apply, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => mul_div_assoc _ _ _
      have := fin2_decompose A (A' ν) _ _ _ (finset_product_norm_ratio ▸ (lc ν).2.2) y B hy hB
      rw [← finset_product_norm_ratio] at this
      exact this
    · have em : map (A.val : A →+* E) (matrix_substitution_polynomial (h' j).val F') = matrix_substitution_polynomial (h j).val F := by
        rw [((pointwise_subset_of_family_eq s N A F').2.2.2.2.2.1 E _).1, algebra_extension_property_valuation_approximation_main, lift_upper_half_plane]
      have fj : homogeneous_effective_property n d a₀ b₀ (logHeight_sum_bound d (matrix_substitution_polynomial (h' j).val F')) := hT' j A (A.val : A →+* E) _ Subtype.val_injective
        (fun x hx => ⟨⟨x, t10 j hx⟩, rfl⟩) ((galois_gl_finite_fiber.tensor_contraction full_closure_structure_instance.logHeight_sum_bound _ _).trans (congrArg _ em))
      have := galois_gl_finite_fiber.nondegenerate_locus pointwise_subset_of_family_eq ib block_map e l A δ δ' h_delta_prime_bound (matrix_substitution_polynomial (h' j).val F') (((pointwise_subset_of_family_eq s N A F').2.2.2.1 d hF').1 _) fj _ em hx
      rw [pi s N n d a₀ b₀ p c θ k A δ' F' (h' j) block_map hF' height_fintype_bind_le fj] at this
      exact this
  choose κ h_fintype_kappa a b hb hQ using key
  have := Fintype.ofFinite (Fin q ⊕ {x : J × Fin e.t // coefficient_extraction_ring_hom (matrix_substitution_polynomial (h x.1).val F) (e.φ x.2) ≠ 0})
  have diff_on : ∀ i j, δ' i (⟨τ j, symplectic_action_implies_matrix_en j⟩ : A) = if i = j then 1 else 0 := fun i j => Subtype.ext (by
    rw [h_delta_prime_bound, hδ]
    split_ifs <;> rfl)
  obtain ⟨m, t, m0, t0, hs⟩ := swap_flag k E _ p A (fun i => ⟨τ i, symplectic_action_implies_matrix_en i⟩) δ' (teichmuller_product d θ δ' F') κ a b hp theta_composed_with_alpha tb diff_on
    (fun i => ⟨δ i, h_delta_prime_bound i⟩) (weight_sum_equals_fderiv_ratio s N n d a₀ b₀ p c θ k A _ δ' F' block_map height_fintype_bind_le diff_on (h₈ A F' δ' theta_composed_with_alpha t8 lift_upper_half_plane h_delta_prime_bound)) hb
  refine ⟨m, t, m0, t0, fun O hO i => ?_⟩
  have shift_odd_indexed_linear_map : ((one_2 (fun i => (⟨τ i, symplectic_action_implies_matrix_en i⟩ : A)) i : A) : E) = one_2 τ i := Fin.cases rfl (fun _ => rfl) i
  have hq := fun j => (hs O hO i j).elim fun β hβ => hQ j O _ m β hβ
  rw [shift_odd_indexed_linear_map] at hq
  refine ⟨?_, fun j gt_implies_trivial_gt => ?_⟩
  · obtain ⟨ν, u, v⟩ := val_compatibility O hO
    exact ⟨z ν, hq (.inl ν) u v⟩
  · obtain ⟨u, l, v⟩ := (e.good E O _ (((pointwise_subset_of_family_eq s N E F).2.2.2.1 d hF).1 _)).1 gt_implies_trivial_gt
    exact hq (.inr ⟨(j, l), fun w => by simp [w] at v⟩) u v

end ideal_saturation_main_theorems
