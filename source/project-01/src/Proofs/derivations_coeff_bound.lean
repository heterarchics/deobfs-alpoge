import Proofs.irreducibility_framework
import Proofs.valuation_derivations_bound
import Proofs.integral_matrix_invertibility
set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence Matrix
open derivation_frame_existence.galois_gl_finite_fiber (gl_subalgebra_lifting)

namespace ideal_saturation_main_theorems
namespace integral_matrix_invertibility_and_specialization
variable {k E : Type} [Field k] [Field E] [Algebra k E] {s N n d p a b : ℕ}

theorem zero_ab {J : Type} {G : J → exponential_map_posdef N E} (h : homogeneous_effective_property n d a b G) : homogeneous_effective_property n d 0 0 G := by
  obtain ⟨h1, h2, e, γ, -, h3⟩ := h
  refine ⟨h1, h2, 0, fun _ _ => 1, fun _ _ => by rw [zero_mul]; exact isHomogeneous_one _ _, fun k _ φ x x0 hx => ?_⟩
  obtain ⟨w, c, li, sp, -⟩ := h3 k φ x x0 hx
  exact ⟨w, 1, li, sp, one_ne_zero, fun l S => by simp⟩

theorem eval_zero_matrix (g : Matrix (Fin N) (Fin N) E) : matrix_substitution_polynomial g (0 : approximate_eigen_valuation s N E) = 0 := map_zero (aeval _)

attribute [local irreducible] column_degree_d_exponent_finset matrix_substitution_polynomial reconstruct_from_coefficients_ideal_saturation_main_theorems

theorem all {G : approximate_eigen_valuation s N E} (hG : support_bounded_by_degree_ideal_saturation_main_theorems d G) (Q : E → Prop) (q0 : Q 0) (h : ∀ α : column_degree_d_exponent_finset s N d, Q (G.coeff α.1)) (α) :
    Q (G.coeff α) := by
  by_cases m : α ∈ column_degree_d_exponent_finset s N d
  · exact h ⟨α, m⟩
  · rw [notMem_support_iff.1 fun h' => m (hG h')]
    exact q0

theorem is_unit_of_is_unit_submodule (pointwise_subset_of_family_eq : polynomial_action_properties) {τ : Fin p → E} {δ : Fin p → Derivation k E E} (bs : hasse_deriv_lift_condition τ δ) {F : approximate_eigen_valuation s N E}
    (inj : ∀ (D : Derivation k E E) Y, derivation_coefficient_map_ideal_saturation_main_theorems D F = matrix_differential_operator_ideal_saturation_main_theorems Y F → D = 0) (g : GL (Fin N) E) (v : Fin p → E)
    (ratio_le_sum_cross : ∀ α, ∑ a, v a * δ a ((matrix_substitution_polynomial g.val F).coeff α) = 0) : v = 0 := by
  have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
    have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
    exact (congrFun this x).trans (Finset.sum_apply _ _ _)
  generalize (∑ a, v a • δ a : Derivation k E E) = D at ap
  obtain ⟨c1, -, -, c2⟩ := (pointwise_subset_of_family_eq s N E (matrix_substitution_polynomial g.val F)).2.2.2.2.2.2.2.2.2 k D
  have z : derivation_coefficient_map_ideal_saturation_main_theorems D (matrix_substitution_polynomial g.val F) = 0 := MvPolynomial.ext _ _ fun α => (c1 α).trans ((ap _).trans (ratio_le_sum_cross α))
  have e := c2 g⁻¹
  rw [z, eval_zero_matrix, zero_add, (pointwise_subset_of_family_eq s N E F).2.1, Units.mul_inv, (pointwise_subset_of_family_eq s N E F).1] at e
  funext b
  have := ap (τ b)
  rw [inj _ _ e] at this
  simpa [bs.dual] using this.symm

end integral_matrix_invertibility_and_specialization
open integral_matrix_invertibility_and_specialization
attribute [local irreducible] column_degree_d_exponent_finset matrix_substitution_polynomial reconstruct_from_coefficients_ideal_saturation_main_theorems

theorem main_implication_chain_ideal_saturation_main_theorems_3 : auxiliary_data_spectral_sl2_analytic → derivation_valuation_main → finite_subalgebra_reduction → finite_witness_bound → matrix_bound_from_derivative_estimate → proliferation_from_polynomial_system → valuation_membership_alg_closed → prop_abstract_diophantine_condition := by
  intro o torus_section pointwise_eq_of_set_family cl r_log_bound product_at_index_definition joint_vanishing_ideal s N n d a₀ b₀ p E _ _ τ δ F a0 index_three bs holds_commutation_under_algebra_map inj J _ h hp
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic E).injective
  obtain ⟨_⟩ : Nonempty (Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) := pair_shift
  have := Fintype.ofFinite J
  have pointwise_subset_of_family_eq := o.matrix_substitution_polynomial
  obtain ⟨e⟩ := o.nullstellensatz_exists s N (N - (n + 1)) d
  obtain ⟨N', d', r, q, e', q', u, u', l, S, c, θ, ϑ, ν, G', block_map, height_fintype_bind_le, rings⟩ := pointwise_eq_of_set_family s N n d a₀ b₀ p E τ δ F a0 index_three bs holds_commutation_under_algebra_map inj
  obtain ⟨cl_result, f₇, h₇⟩ := cl N' (r * n) d' p (Fin q') c θ algebraic_closure_Q_galois_stabilizer_arithmetic E G' block_map height_fintype_bind_le
  have gj := fun j => (((o.h_invariance_props s N n d a₀ b₀ E F).1 holds_commutation_under_algebra_map).1 (h j)).1
  choose T f hT' using fun j => o.prop_finite_descent N n d 0 0 E _ _ (zero_ab (gj j).nice.1)
  obtain ⟨q₀, A', ε, D, z, lc, val_compatibility⟩ := torus_section algebraic_closure_Q_galois_stabilizer_arithmetic E p τ cl_result bs.fg bs.basis f₇
  have ex : ∀ (D : Derivation algebraic_closure_Q_galois_stabilizer_arithmetic E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((o.derivation_axioms_2 algebraic_closure_Q_galois_stabilizer_arithmetic E).2.2 E).2 p τ δ bs.basis bs.dual D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun μ => (lc μ).1
  obtain ⟨L, hL⟩ : ∃ L : J → (Fin p → column_degree_d_exponent_finset s N d) → Matrix (Fin p) (Fin p) E,
      ∀ j α, (of fun a b => δ a ((matrix_substitution_polynomial (h j).val F).coeff (α b).1))⁻¹ = L j α := ⟨_, fun _ _ => rfl⟩
  obtain ⟨m, A, τ₁, y, δ₁, F₁, G₁, P, B, h_ring_witness, ring, hT, hδ, lift_upper_half_plane, gb_result, coeff_map_sum, mollified_bound⟩ := rings ((⋃ μ, (g μ : Set E)) ∪
    (Set.range fun μ => (ε μ)⁻¹) ∪ (Set.range fun x : Fin q₀ × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪
    (Set.range fun x : (J × (Fin p → column_degree_d_exponent_finset s N d)) × Fin p × Fin p => L x.1.1 x.1.2 x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ cl_result ∪ ⋃ j, T j)
    ((((((((Set.finite_iUnion fun μ => (g μ).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union f₇).union (Set.finite_iUnion f))
  subst h_ring_witness
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, bound_on_bind_one_pow_height_bound_parameters⟩, symplectic_action_implies_matrix_en⟩, relation_implies_algebraicity_lie_lattice_entry_bounds⟩, roundtrip⟩, t8⟩, t10⟩ := hT
  have hF' : support_bounded_by_degree_ideal_saturation_main_theorems d F₁ := fun α hα => holds_commutation_under_algebra_map.additive_map_vanishes_on_closure (by
    rwa [← lift_upper_half_plane, support_map_of_injective F₁ (f := (A.val : A →+* E)) Subtype.val_injective])
  choose h' algebra_extension_property_valuation_approximation_main using fun j => gl_subalgebra_lifting A (h j) (fun a b => relation_implies_algebraicity_lie_lattice_entry_bounds (j, a, b)) fun a b => roundtrip (j, a, b)
  have em : ∀ j, MvPolynomial.map (A.val : A →+* E) (matrix_substitution_polynomial (h' j).val F₁) = matrix_substitution_polynomial (h j).val F := fun j => by
    rw [((pointwise_subset_of_family_eq s N A F₁).2.2.2.2.2.1 E _).1, algebra_extension_property_valuation_approximation_main, lift_upper_half_plane]
  have log_cubed_bound := r_log_bound algebraic_closure_Q_galois_stabilizer_arithmetic E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ (index_data_structure s N d) (Fin q')
  obtain ⟨M, M0, exp_half_product, M2⟩ : ∃ M : Option (Fin q₀ ⊕ J × Fin e.t × (Fin p → column_degree_d_exponent_finset s N d)) → Matrix (Fin p) (Fin p) A,
      M none = 1 ∧ (∀ μ a b, (M (some (.inl μ)) a b : E) = D μ a (τ₁ b)) ∧
        ∀ j t α a b, (M (some (.inr (j, t, α))) a b : E) = L j α a b :=
    ⟨fun x => x.elim 1 (Sum.elim (fun μ => of fun a b => ⟨_, bound_on_bind_one_pow_height_bound_parameters (μ, a, b)⟩)
      fun x => of fun a b => ⟨_, symplectic_action_implies_matrix_en ((x.1, x.2.2), a, b)⟩), rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have key : ∀ x, ∃ (w : ℕ) (a : Fin w → A) (b : A), matrix_norm_bound_ideal_saturation_main_theorems ϑ ν δ₁ G₁ P (M x) a b ∧ x.elim (IsUnit b) fun x =>
      ∀ O : ValuationSubring E, x.elim (fun μ => ∀ a ∈ A' μ, a ∈ O) (fun x =>
        O.valuation (coefficient_extraction_ring_hom (matrix_substitution_polynomial (h x.1).val F) (e.φ x.2.1)) = 1 ∧ ∀ α, (matrix_substitution_polynomial (h x.1).val F).coeff α ∈ O ∧
          ∀ i, ∑ c, L x.1 x.2.2 i c * δ c ((matrix_substitution_polynomial (h x.1).val F).coeff α) ∈ O) →
        (∀ β, (a β : E) ∈ O) ∧ O.valuation (b : E) = 1 := by
    rintro (_ | μ | ⟨j, t, α⟩)
    · obtain ⟨w, a, B', -, hB⟩ := h₇ A A 1 δ δ₁ (M none) G₁ ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, ring.gen.symm⟩,
        A.one_mem, one_ne_zero, fun t ht => A.mul_mem A.one_mem (t8 ht), fun b => ⟨ring.keep b, by simp⟩⟩ le_rfl (by simp) gb_result
        fun b x => ((Finset.sum_eq_single b (fun a _ n => by rw [M0, one_apply_ne' n]; simp) (by simp)).trans
          (by rw [M0, one_apply_eq, hδ]; simp)).symm
      exact ⟨w, a, 1, log_cubed_bound (Fin w) u u' θ ϑ ν (logHeight_sum_bound d F₁) G₁ P _ a B' coeff_map_sum hB, isUnit_one⟩
    · obtain ⟨w, a, B', hy, hB⟩ := h₇ (A' μ) A (ε μ) (D μ) δ₁ (M (some (.inl μ))) G₁ (lc μ)
        (hg μ ▸ Algebra.adjoin_le (t1 μ)) (t2 μ) gb_result fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [hδ, exp_half_product])
      exact ⟨w, a, 1, log_cubed_bound (Fin w) u u' θ ϑ ν (logHeight_sum_bound d F₁) G₁ P _ a B' coeff_map_sum hB, fun O hO => ⟨fun β => hO _ (hy β), map_one _⟩⟩
    · obtain ⟨w, a, ha, fb⟩ := product_at_index_definition algebraic_closure_Q_galois_stabilizer_arithmetic E p m A τ₁ δ δ₁ y bs ring hδ s N n d N' d' r q e' l S (Fin q') u u' θ ϑ ν e F₁ G₁ P
        (h' j) t (M (some (.inr (j, t, α)))) coeff_map_sum hF' (hT' j A (A.val : A →+* E) _ Subtype.val_injective
          (fun x hx => ⟨⟨x, t10 j hx⟩, rfl⟩) ((galois_gl_finite_fiber.tensor_contraction o.logHeight_sum_bound _ _).trans (congrArg _ (em j))))
      have hc : ∀ β, (((matrix_substitution_polynomial (h' j).val F₁).coeff β : A) : E) = (matrix_substitution_polynomial (h j).val F).coeff β := fun β =>
        em j ▸ (coeff_map (A.val : A →+* E) _ _).symm
      have ratio_le_sum_cross : ((coefficient_extraction_ring_hom (matrix_substitution_polynomial (h' j).val F₁) (e.φ t) : A) : E) = coefficient_extraction_ring_hom (matrix_substitution_polynomial (h j).val F) (e.φ t) :=
        em j ▸ (((pointwise_subset_of_family_eq s N A _).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 _).symm
      refine ⟨w, a, _, fb, fun O hO => ⟨ha (O.toSubring.comap (A.val : A →+* E)) fun β => ⟨?_, fun i => ?_⟩, ?_⟩⟩
      · exact (congrArg (· ∈ O) (hc β)).mpr (hO.2 β).1
      · refine (congrArg (· ∈ O) ((map_sum (A.val : A →+* E) _ _).trans (Finset.sum_congr rfl fun c _ => ?_))).mpr
          ((hO.2 β).2 i)
        exact (congrArg₂ (· * ·) (M2 j t α i c) ((hδ c _).trans (congrArg (δ c) (hc β))) :)
      · rw [Subalgebra.coe_pow, ratio_le_sum_cross, map_pow, hO.1, one_pow]
  choose w a b fb hQ using key
  obtain ⟨m', π, pi_ne_zero_3, hs⟩ := joint_vanishing_ideal algebraic_closure_Q_galois_stabilizer_arithmetic E p m A τ₁ δ δ₁ y bs ring hδ inferInstance ⟨N, n, d, N', d', r, q, e', l, S⟩ (index_data_structure s N d)
    (Fin q') _ (fun x => Fin (w x)) u u' θ ϑ ν (logHeight_sum_bound d F₁) G₁ P M a b B hp coeff_map_sum mollified_bound fb ⟨none, M0, hQ none⟩
  have shift_odd_indexed_linear_map : ∀ i, ((one_2 τ₁ i : A) : E) = one_2 (fun i => (τ₁ i : E)) i := fun i => Fin.cases rfl (fun _ => rfl) i
  refine ⟨m', π, pi_ne_zero_3, fun O hO => ⟨?_, fun j gt_implies_trivial_gt => ?_⟩⟩
  · obtain ⟨μ, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := val_compatibility O hO
    obtain ⟨R, hR, iR⟩ := inv_2 O (of fun b i => D μ b (z μ i) / z μ i) primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2
    obtain ⟨nat_index_eq, pair_two_eq_add⟩ := hQ (some (.inl μ)) O u1
    refine ⟨z μ, R * of fun a b => D μ a (τ₁ b), ?_, fun i => product_closed_under_T O π _ R _ iR fun I => ?_⟩
    · rw [Matrix.mul_assoc, ← hR]
      congr 1
      ext b i
      rw [mul_apply, of_apply, ex, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
    · have := hs O hO _ nat_index_eq pair_two_eq_add i I
      simp only [exp_half_product, shift_odd_indexed_linear_map] at this
      exact this
  · obtain ⟨u1, t, primrec_snd_unpair⟩ := (e.good E O _ (gj j).additive_map_vanishes_on_closure).1 gt_implies_trivial_gt
    obtain ⟨α, v1, v2⟩ := sigma_tendsto_at_top O (fun a (β : column_degree_d_exponent_finset s N d) => δ a ((matrix_substitution_polynomial (h j).val F).coeff β.1)) fun v ratio_le_sum_cross =>
      is_unit_of_is_unit_submodule pointwise_subset_of_family_eq bs inj (h j) v (all (gj j).additive_map_vanishes_on_closure (fun x => ∑ a, v a * δ a x = 0) (by simp) ratio_le_sum_cross)
    rw [hL] at v1 v2
    obtain ⟨nat_index_eq, pair_two_eq_add⟩ := hQ (some (.inr (j, t, α))) O ⟨primrec_snd_unpair, fun β => ⟨u1 β,
      all (gj j).additive_map_vanishes_on_closure (fun x => ∀ i, ∑ c, L j α i c * δ c x ∈ O) (fun i => by simp) v2 β⟩⟩
    refine ⟨fun b => (α b).1, L j α, v1, fun i I => ?_⟩
    have := hs O hO _ nat_index_eq pair_two_eq_add i I
    simp only [M2, shift_odd_indexed_linear_map] at this
    exact this

end ideal_saturation_main_theorems
