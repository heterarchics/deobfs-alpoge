import Proofs.derivation_quadratic_form

noncomputable section

open MvPolynomial

namespace derivation_frame_existence
namespace galois_gl_finite_fiber
variable {k E : Type} [Field k] [Algebra k ℂ] [Field E] [Algebra k E] {n d r p : ℕ}

def bounded_by_m (A : Subalgebra k E) (W : (A →ₐ[k] ℂ) → ℝ) (Q : ValuationSubring E → E → ℕ → Prop) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (a : κ → A) (b : A),
    (b ≠ 0 ∧ ∃ B : ℝ, ∀ φ : A →ₐ[k] ℂ, W φ * ‖φ b‖ ^ 2 ≤ B * ∑ β, ‖φ (a β)‖ ^ 2) ∧
      ∀ (O : ValuationSubring E) (w : E) (m : ℕ) (β : κ), O.valuation (w * (b : E) ^ m) ≤ O.valuation (a β : E) ^ m → Q O w m

theorem ring_hom_commutes_with_det {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (g : Fin p → Fin p → A) :
    f (Matrix.of g).det = (Matrix.of fun i j => f (g i j)).det := f.map_det _

theorem fin2_decompose (A A' : Subalgebra k E) (W : (A →ₐ[k] ℂ) → ℝ) (b : A) (N : E) (h0 : (b : E) * N ≠ 0) {q : ℕ} (y : Fin q → A)
    (B : ℝ) (hy : ∀ i, (y i : E) ∈ A') (hB : ∀ φ : A →ₐ[k] ℂ, W φ * ‖φ b‖ ^ 2 ≤ B * ∑ i, ‖φ (y i)‖ ^ 2) :
    bounded_by_m A W fun O w m => (∀ a ∈ A', a ∈ O) → O.valuation (b * N) = 1 → O.valuation w ≤ O.valuation N ^ m := by
  refine ⟨Fin q, inferInstance, y, b, ⟨fun h => h0 (by simp [h]), B, hB⟩, fun O w m β h hO h1 => ?_⟩
  have h2 : O.valuation (w * (b : E) ^ m) ≤ 1 := h.trans (pow_le_one' ((O.valuation_le_one_iff _).2 (hO _ (hy β))) m)
  calc O.valuation w = O.valuation (w * (b : E) ^ m) * O.valuation N ^ m := by
        rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← map_mul O.valuation (b : E), h1, one_pow, mul_one]
    _ ≤ O.valuation N ^ m := mul_le_of_le_one_left' h2

theorem nondegenerate_locus (pointwise_subset_of_family_eq : subst_operational_identities) (ib : derivation_coefficient_bound_derivation_frame_existence) {c : ℝ} {θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)}
    (block_map : theta_structure_extended d r c θ) (e : NullstellensatzCertificate n d) (l : Fin e.s) (A : Subalgebra k E) (δ : Fin p → Derivation k E E)
    (δ' : Fin p → Derivation k A A) (hδ : ∀ i (a : A), (δ' i a : E) = δ i a) (G : MvPolynomial (Fin n) A)
    (hG : G.IsHomogeneous d) (G₀ : MvPolynomial (Fin n) E) (e0 : map (A.val : A →+* E) G = G₀) (h0 : val G₀ (e.φ l) ≠ 0) :
    bounded_by_m A (teichmuller_product θ δ' G) fun O w m => (∀ α, G₀.coeff α ∈ O) → O.valuation (val G₀ (e.φ l)) = 1 → ∃ α : Fin p → subexponential_growth_ultrafilter_limit_independence n,
      O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (G₀.coeff (α b))).det ^ m := by
  classical
  obtain ⟨a, B, hB⟩ := ib n d r p c θ e l block_map
  obtain ⟨-, -, -, -, -, e6_weight_finset, -, -, -, h_construction⟩ := pointwise_subset_of_family_eq n A G
  have ratio_le_sum_cross : val G₀ (e.φ l) = (val G (e.φ l) : A) := e0 ▸ (e6_weight_finset E (A.val : A →+* E)).2.2.2.1 _
  have hc : ∀ α, G₀.coeff α = (G.coeff α : A) := fun α => e0 ▸ coeff_map _ _ _
  obtain ⟨u, u0, u1⟩ : ∃ u : Option (bounded_multi_indices n d) → A, u none = 1 ∧ ∀ α, u (some α) = G.coeff α :=
    ⟨fun o => o.elim 1 fun α => G.coeff α, rfl, fun _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin p → bounded_multi_indices n d) → A, ∀ α, μ α = (Matrix.of fun i j => δ' i (G.coeff (α j))).det :=
    ⟨_, fun _ => rfl⟩
  refine ⟨Option (bounded_multi_indices n d) × (Fin p → bounded_multi_indices n d), inferInstance, fun x => u x.1 ^ a * μ x.2, val G (e.φ l) ^ p,
    ⟨pow_ne_zero _ fun h => h0 (by rw [ratio_le_sum_cross, h]; rfl), max B 0, fun φ => ?_⟩, ?_⟩
  · obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun o => ‖φ (u o)‖) Finset.univ_nonempty
    have h1 := hB (map (φ : A →+* ℂ) G) (fun i => map (φ : A →+* ℂ) (extend_derivation_to_poly (δ' i) G)) ‖φ (u o)‖ (hG.map _)
      (fun i => ((h_construction k _).2.1 d hG).map _) (by simpa [u0] using ho none (Finset.mem_univ _)) (fun α => by
        rw [coeff_map]
        by_cases h : α ∈ bounded_multi_indices n d
        · have := ho (some ⟨α, h⟩) (Finset.mem_univ _)
          rw [u1] at this
          exact this
        · rw [hG.coeff_eq_zero fun h' => h (by simpa [bounded_multi_indices, Finsupp.degree_eq_sum] using h'), map_zero, norm_zero]
          exact norm_nonneg _)
    have h2 : ∀ α : Fin p → bounded_multi_indices n d,
        (Matrix.of fun i j => (map (φ : A →+* ℂ) (extend_derivation_to_poly (δ' i) G)).coeff (α j)).det = φ (μ α) := fun α => by
      rw [hμ]
      refine Eq.trans ?_ (ring_hom_commutes_with_det (φ : A →+* ℂ) _).symm
      simp only [coeff_map, fun i => (h_construction k (δ' i)).1]
    simp only [h2] at h1
    rw [(e6_weight_finset ℂ (φ : A →+* ℂ)).2.2.2.1, mul_assoc] at h1
    rw [map_pow]
    refine h1.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _))
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun o => ∑ α, ‖φ (u o ^ a * μ α)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ o))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_pow, norm_mul, norm_pow]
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

omit [Algebra k ℂ] in
theorem gl_subalgebra_lifting (A : Subalgebra k E) (h : GL (Fin n) E) (h1 : ∀ i j, h.val i j ∈ A) (h2 : ∀ i j, (h⁻¹).val i j ∈ A) :
    ∃ g : GL (Fin n) A, g.val.map (A.val : A →+* E) = h.val := by
  have inj : Function.Injective ((A.val : A →+* E).mapMatrix : Matrix (Fin n) (Fin n) A → _) :=
    Matrix.map_injective Subtype.val_injective
  exact ⟨⟨Matrix.of fun i j => ⟨_, h1 i j⟩, Matrix.of fun i j => ⟨_, h2 i j⟩,
    inj (by rw [map_mul, map_one]; exact h.mul_inv), inj (by rw [map_mul, map_one]; exact h.inv_mul)⟩, rfl⟩

omit [Algebra k ℂ] in
theorem mem_and_inv_mem_implies_reduction_nonzero {O : ValuationSubring E} (hO : Over k O) {x : k} (hx : x ≠ 0) : O.valuation (algebraMap k E x) = 1 := by
  refine ((O.valuation_le_one_iff _).2 (hO x)).antisymm ?_
  have := mul_le_of_le_one_right' (a := O.valuation (algebraMap k E x)) ((O.valuation_le_one_iff _).2 (hO x⁻¹))
  rwa [← map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one] at this

end galois_gl_finite_fiber

open galois_gl_finite_fiber in
theorem main_theorem_assembly_derivation_frame_existence : height_bounds_and_homogenization → nullstellensatz_certificates_exist → subst_operational_identities → integral_model_coefficient_characterization → derivation_axioms → filter_structure_shift_lift_convexity → derivation_independence_property → derivation_form_gl_invariance → derivation_coefficient_bound_derivation_frame_existence →
    exterior_power_derivations → preservation_of_algebraic_independence → existence_of_good_subalgebras → valuation_bound_with_derivations_derivation_frame_existence → Core := by
  intro hm e_anticommutation pointwise_subset_of_family_eq gi fourier_transform_sum_a_identity st weight_sum_equals_fderiv_ratio pi ib tuple_x sp torus_section swap_flag n d p k E J _ _ _ _ _ τ δ F h hd hp fg tb hδ hF sum_is_type_fn inj
  classical
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨r, c, θ, block_map⟩ := hm n d (by omega)
  obtain ⟨e⟩ := e_anticommutation n d
  have commutator_N_d : ∀ (A : Type) [CommRing A] [Algebra k A] (G : MvPolynomial (Fin n) A) (D : Derivation k A A) α,
      (extend_derivation_to_poly D G).coeff α = D (G.coeff α) := fun A _ _ G D => ((pointwise_subset_of_family_eq n A G).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨cl_result, f₇, h₇⟩ := tuple_x n d r p c θ k E F block_map (by omega) hF sum_is_type_fn
  obtain ⟨h_witness_1_2, h_sp_result, h₈⟩ := sp n d p k E F (fun a => extend_derivation_to_poly (δ a) F) (by omega) hF sum_is_type_fn fun v Y ratio_le_sum_cross => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    have z := inj (∑ a, v a • δ a) Y (Eq.trans (MvPolynomial.ext _ _ fun α => by
      rw [commutator_N_d, ap, coeff_sum]
      simp only [coeff_smul, commutator_N_d, smul_eq_mul]) ratio_le_sum_cross)
    funext b
    have := ap (τ b)
    rw [z] at this
    simpa [hδ] using this.symm
  obtain ⟨q, A', ε, D, z, lc, val_compatibility⟩ := torus_section k E p τ cl_result fg tb f₇
  have ex : ∀ (D : Derivation k E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((fourier_transform_sum_a_identity k E).2.2 E).2 p τ δ tb hδ D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun ν => (lc ν).1.1
  obtain ⟨A, theta_composed_with_alpha, fr, hT, δ', h_delta_prime_bound⟩ := st k E (Fin p) ((⋃ ν, (g ν : Set E)) ∪ (Set.range fun ν => (ε ν)⁻¹) ∪
    (Set.range fun x : Fin q × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪ Set.range τ ∪ F.coeffs ∪
    (Set.range fun x : J × Fin n × Fin n => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin n × Fin n => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ h_witness_1_2) δ fg
    ((((((((Set.finite_iUnion fun ν => (g ν).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union F.coeffs.finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union h_sp_result)
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, bound_on_bind_one_pow_height_bound_parameters⟩, symplectic_action_implies_matrix_en⟩, height_decrease_and_nor_bound_conclusion⟩, relation_implies_algebraicity_lie_lattice_entry_bounds⟩, roundtrip⟩, t8⟩ := hT
  obtain ⟨F', lift_upper_half_plane⟩ := (mem_range_map_iff_coeffs_subset (f := (A.val : A →+* E)) (x := F)).2 fun x hx => ⟨⟨x, height_decrease_and_nor_bound_conclusion hx⟩, rfl⟩
  have hF' : F'.IsHomogeneous d := IsHomogeneous.of_map (f := (A.val : A →+* E)) Subtype.val_injective (lift_upper_half_plane ▸ hF)
  obtain ⟨subspace_rank_closure, ind⟩ := h₈ A F' (fun a => extend_derivation_to_poly (δ' a) F') t8 lift_upper_half_plane fun a => MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, commutator_N_d, commutator_N_d, ← lift_upper_half_plane, coeff_map]
    exact h_delta_prime_bound _ _
  choose h' algebra_extension_property_valuation_approximation_main using fun j => gl_subalgebra_lifting A (h j) (fun a b => relation_implies_algebraicity_lie_lattice_entry_bounds (j, a, b)) fun a b => roundtrip (j, a, b)
  have key : ∀ j : Fin q ⊕ {x : J × Fin e.s // val (subst (h x.1).val F) (e.φ x.2) ≠ 0}, bounded_by_m A (teichmuller_product θ δ' F') (j.elim
      (fun ν O w m => (∀ a ∈ A' ν, a ∈ O) → O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1 →
        O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (z ν b) / z ν b).det ^ m)
      fun x O w m => (∀ α, (subst (h x.1.1).val F).coeff α ∈ O) → O.valuation (val (subst (h x.1.1).val F) (e.φ x.1.2)) = 1 →
        ∃ α : Fin p → subexponential_growth_ultrafilter_limit_independence n, O.valuation w ≤
          O.valuation (Matrix.of fun b a => δ a ((subst (h x.1.1).val F).coeff (α b))).det ^ m) := by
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
    · have := nondegenerate_locus pointwise_subset_of_family_eq ib block_map e l A δ δ' h_delta_prime_bound (subst (h' j).val F') ((pointwise_subset_of_family_eq n A F').2.2.1 _ d hF') (subst (h j).val F)
        (by rw [((pointwise_subset_of_family_eq n A F').2.2.2.2.2.1 E _).1, algebra_extension_property_valuation_approximation_main, lift_upper_half_plane]) hx
      rw [pi n d r p c θ k A δ' F' (h' j) block_map hF' subspace_rank_closure] at this
      exact this
  choose κ h_fintype_kappa a b hb hQ using key
  have := Fintype.ofFinite (Fin q ⊕ {x : J × Fin e.s // val (subst (h x.1).val F) (e.φ x.2) ≠ 0})
  obtain ⟨m, s, m0, s0, hs⟩ := swap_flag k E _ p A (fun i => ⟨τ i, symplectic_action_implies_matrix_en i⟩) δ' (teichmuller_product θ δ' F') κ a b hp theta_composed_with_alpha tb
    (fun i j => Subtype.ext (by
      rw [h_delta_prime_bound, hδ]
      split_ifs <;> rfl)) (fun i => ⟨δ i, h_delta_prime_bound i⟩) (weight_sum_equals_fderiv_ratio n d r p c θ k A δ' F' block_map.toadmissible_form_structure hF' subspace_rank_closure ind) hb
  refine ⟨m, s, m0, s0, fun O hO i => ?_⟩
  have shift_odd_indexed_linear_map : ((one_2 (fun i => (⟨τ i, symplectic_action_implies_matrix_en i⟩ : A)) i : A) : E) = one_2 τ i := Fin.cases rfl (fun _ => rfl) i
  have hq := fun j => (hs O hO i j).elim fun β hβ => hQ j O _ m β hβ
  rw [shift_odd_indexed_linear_map] at hq
  refine ⟨?_, fun j gt_implies_trivial_gt => ?_⟩
  · obtain ⟨ν, u, v⟩ := val_compatibility O hO
    exact ⟨z ν, hq (.inl ν) u v⟩
  · obtain ⟨u, l, v⟩ := (gi n d e E O _ ((pointwise_subset_of_family_eq n E F).2.2.1 _ d hF) (by
      rw [← map_natCast (algebraMap k E)]
      exact mem_and_inv_mem_implies_reduction_nonzero hO (Nat.cast_ne_zero.2 (by omega)))).1 gt_implies_trivial_gt
    exact hq (.inr ⟨(j, l), fun w => by simp [w] at v⟩) u v

end derivation_frame_existence
