import Proofs.good_valuation_transfer
import Proofs.ring_hom_invariant_bound
import Proofs.integral_matrix_invertibility
set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence Matrix

namespace ideal_saturation_main_theorems.B
open integral_matrix_invertibility_and_specialization

theorem theorem_assembly_B : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → axiom_structure_exists → integrality_condition_ambient_hypotheses_valuation_transfer → main_approximation_property_ambient_hypotheses_valuation_transfer → nonvanishing_with_valuation_control := by
  intro o el product_at_index_definition pointwise_eq_of_set_family N n d p E R J H _ _ _ _ _ _ τ δ G x bs tr ge gt va equiv_fin_to_finsupp hp inj
  classical
  have torus_section := o.derivation_valuation_main_2
  have cl := o.finite_witness
  have r_log_bound := o.scaling_pres_cond
  have joint_vanishing_ideal := o.valuation_mem_alg_closed
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic E).injective
  obtain ⟨_⟩ : Nonempty (Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) := pair_shift
  obtain ⟨e⟩ := el N (N - (n + 1)) d J
  obtain ⟨W, all⟩ : ∃ W : Finset (Fin N →₀ ℕ), ∀ h (Q : E → Prop), Q 0 → (∀ u : J × W, Q ((G h u.1).coeff u.2.1)) →
      ∀ j α, Q ((G h j).coeff α) := by
    refine ⟨Finset.univ.biUnion fun u : Option H × J => (G u.1 u.2).support, fun h Q q0 k j α => ?_⟩
    by_cases m : α ∈ (G h j).support
    · exact k (j, ⟨α, Finset.mem_biUnion.2 ⟨(h, j), Finset.mem_univ _, m⟩⟩)
    · rw [notMem_support_iff.1 m]
      exact q0
  have ind : ∀ h (v : Fin p → E), (∀ j α, ∑ a, v a * δ a ((G h j).coeff α) = 0) → v = 0 := fun h v ratio_le_sum_cross => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation algebraic_closure_Q_galois_stabilizer_arithmetic E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation algebraic_closure_Q_galois_stabilizer_arithmetic E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    funext b
    have := ap (τ b)
    rw [inj h _ fun j α => (ap _).trans (ratio_le_sum_cross j α)] at this
    simpa [bs.dual] using this.symm
  obtain ⟨N', d', r, q, e', q', u, u', l, S, c, θ, ϑ, ν, G', block_map, height_fintype_bind_le, sum_is_type_fn, rings⟩ :=
    pointwise_eq_of_set_family N n d p E R J H τ δ G x bs tr ge gt va equiv_fin_to_finsupp
  obtain ⟨cl_result, f₇, h₇⟩ := cl N' (r * n) d' p (Fin q') c θ algebraic_closure_Q_galois_stabilizer_arithmetic E G' block_map height_fintype_bind_le
  obtain ⟨q₀, A', ε, D, z, lc, val_compatibility⟩ := torus_section algebraic_closure_Q_galois_stabilizer_arithmetic E p τ cl_result bs.fg bs.basis f₇
  have ex : ∀ (D : Derivation algebraic_closure_Q_galois_stabilizer_arithmetic E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((o.derivation_axioms_2 algebraic_closure_Q_galois_stabilizer_arithmetic E).2.2 E).2 p τ δ bs.basis bs.dual D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun μ => (lc μ).1
  obtain ⟨L, hL⟩ : ∃ L : Option H → (Fin p → J × W) → Matrix (Fin p) (Fin p) E,
      ∀ j α, (of fun a b => δ a ((G j (α b).1).coeff (α b).2.1))⁻¹ = L j α := ⟨_, fun _ _ => rfl⟩
  obtain ⟨m, A, τ₁, y, δ₁, G₀, G₁, P, B, h_ring_witness, ring, hT, hδ, gb_result, hh, mollified_bound⟩ := rings ((⋃ μ, (g μ : Set E)) ∪
    (Set.range fun μ => (ε μ)⁻¹) ∪ (Set.range fun x : Fin q₀ × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪
    (Set.range fun x : (Option H × (Fin p → J × W)) × Fin p × Fin p => L x.1.1 x.1.2 x.2.1 x.2.2) ∪ cl_result)
    (((((Set.finite_iUnion fun μ => (g μ).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union f₇)
  subst h_ring_witness
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨t1, t2⟩, bound_on_bind_one_pow_height_bound_parameters⟩, symplectic_action_implies_matrix_en⟩, t8⟩ := hT
  have coeff_map_sum := (hh none).2.1
  have log_cubed_bound := r_log_bound algebraic_closure_Q_galois_stabilizer_arithmetic E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ J (Fin q')
  obtain ⟨M, M0, exp_half_product, M2⟩ : ∃ M : Option (Fin q₀ ⊕ Option H × Fin e.t × (Fin p → J × W)) → Matrix (Fin p) (Fin p) A,
      M none = 1 ∧ (∀ μ a b, (M (some (.inl μ)) a b : E) = D μ a (τ₁ b)) ∧
        ∀ j t α a b, (M (some (.inr (j, t, α))) a b : E) = L j α a b :=
    ⟨fun x => x.elim 1 (Sum.elim (fun μ => of fun a b => ⟨_, bound_on_bind_one_pow_height_bound_parameters (μ, a, b)⟩)
      fun x => of fun a b => ⟨_, symplectic_action_implies_matrix_en ((x.1, x.2.2), a, b)⟩), rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have key : ∀ x, ∃ (w : ℕ) (a : Fin w → A) (b : A), matrix_norm_bound_ideal_saturation_main_theorems ϑ ν δ₁ G₁ (P none) (M x) a b ∧ x.elim (IsUnit b) fun x =>
      ∀ O : ValuationSubring E, x.elim (fun μ => ∀ a ∈ A' μ, a ∈ O) (fun x =>
        O.valuation (eval_coeff_hom_ambient_hypotheses_valuation_transfer (G x.1) (e.φ x.2.1)) = 1 ∧ ∀ j α, (G x.1 j).coeff α ∈ O ∧
          ∀ i, ∑ c, L x.1 x.2.2 i c * δ c ((G x.1 j).coeff α) ∈ O) →
        (∀ β, (a β : E) ∈ O) ∧ O.valuation (b : E) = 1 := by
    rintro (_ | μ | ⟨j, t, α⟩)
    · obtain ⟨w, a, B', -, hB⟩ := h₇ A A 1 δ δ₁ (M none) G₁ ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, ring.gen.symm⟩,
        A.one_mem, one_ne_zero, fun t ht => A.mul_mem A.one_mem (t8 ht), fun b => ⟨ring.keep b, by simp⟩⟩ le_rfl (by simp) gb_result
        fun b x => ((Finset.sum_eq_single b (fun a _ n => by rw [M0, one_apply_ne' n]; simp) (by simp)).trans
          (by rw [M0, one_apply_eq, hδ]; simp)).symm
      exact ⟨w, a, 1, log_cubed_bound (Fin w) u u' θ ϑ ν (G₀ none) G₁ (P none) _ a B' coeff_map_sum hB, isUnit_one⟩
    · obtain ⟨w, a, B', hy, hB⟩ := h₇ (A' μ) A (ε μ) (D μ) δ₁ (M (some (.inl μ))) G₁ (lc μ)
        (hg μ ▸ Algebra.adjoin_le (t1 μ)) (t2 μ) gb_result fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [hδ, exp_half_product])
      exact ⟨w, a, 1, log_cubed_bound (Fin w) u u' θ ϑ ν (G₀ none) G₁ (P none) _ a B' coeff_map_sum hB, fun O hO => ⟨fun β => hO _ (hy β), map_one _⟩⟩
    · obtain ⟨w, a, ha, fb⟩ := product_at_index_definition algebraic_closure_Q_galois_stabilizer_arithmetic E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ J (Fin q') u u' θ ϑ ν e
        (G₀ none) (G₀ j) G₁ (P none) (P j) t (M (some (.inr (j, t, α)))) coeff_map_sum (hh j).2.1 sum_is_type_fn (hh j).2.2
      have hc : ∀ i β, (((G₀ j i).coeff β : A) : E) = (G j i).coeff β := fun i β => by
        rw [← (hh j).1]
        exact (coeff_map (A.val : A →+* E) _ _).symm
      have ratio_le_sum_cross : ((eval_coeff_hom_ambient_hypotheses_valuation_transfer (G₀ j) (e.φ t) : A) : E) = eval_coeff_hom_ambient_hypotheses_valuation_transfer (G j) (e.φ t) := by
        rw [← (hh j).1]
        exact (main_rank_bound.commute_with_ring_hom (A.val : A →+* E) _ _).symm
      refine ⟨w, a, _, fb, fun O hO => ⟨ha (O.toSubring.comap (A.val : A →+* E)) fun i' β => ⟨?_, fun i => ?_⟩, ?_⟩⟩
      · exact (congrArg (· ∈ O) (hc i' β)).mpr (hO.2 i' β).1
      · refine (congrArg (· ∈ O) ((map_sum (A.val : A →+* E) _ _).trans (Finset.sum_congr rfl fun c _ => ?_))).mpr
          ((hO.2 i' β).2 i)
        exact (congrArg₂ (· * ·) (M2 j t α i c) ((hδ c _).trans (congrArg (δ c) (hc i' β))) :)
      · rw [Subalgebra.coe_pow, ratio_le_sum_cross, map_pow, hO.1, one_pow]
  choose w a b fb hQ using key
  obtain ⟨m', π, pi_ne_zero_3, hs⟩ := joint_vanishing_ideal algebraic_closure_Q_galois_stabilizer_arithmetic E p m A τ₁ δ δ₁ y bs ring hδ inferInstance ⟨N, n, d, N', d', r, q, e', l, S⟩ J
    (Fin q') _ (fun x => Fin (w x)) u u' θ ϑ ν (G₀ none) G₁ (P none) M a b B hp coeff_map_sum mollified_bound fb ⟨none, M0, hQ none⟩
  have shift_odd_indexed_linear_map : ∀ i, ((one_2 τ₁ i : A) : E) = one_2 (fun i => (τ₁ i : E)) i := fun i => Fin.cases rfl (fun _ => rfl) i
  refine ⟨m', π, pi_ne_zero_3, fun O hO => ⟨?_, fun j gt_implies_trivial_gt => ?_⟩⟩
  · obtain ⟨μ, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := val_compatibility O hO
    obtain ⟨R₁, hR, iR⟩ := inv_2 O (of fun b i => D μ b (z μ i) / z μ i) primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2
    obtain ⟨nat_index_eq, pair_two_eq_add⟩ := hQ (some (.inl μ)) O u1
    refine ⟨z μ, R₁ * of fun a b => D μ a (τ₁ b), ?_, fun i => product_closed_under_T O π _ R₁ _ iR fun I => ?_⟩
    · rw [Matrix.mul_assoc, ← hR]
      congr 1
      ext b i
      rw [mul_apply, of_apply, ex, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
    · have := hs O hO _ nat_index_eq pair_two_eq_add i I
      simp only [exp_half_product, shift_odd_indexed_linear_map] at this
      exact this
  · obtain ⟨u1, t, primrec_snd_unpair⟩ := (e.good E O _ (equiv_fin_to_finsupp j).1.1).1 gt_implies_trivial_gt
    obtain ⟨α, v1, v2⟩ := sigma_tendsto_at_top O (fun a (β : J × W) => δ a ((G j β.1).coeff β.2.1)) fun v ratio_le_sum_cross =>
      ind j v (all j (fun x => ∑ a, v a * δ a x = 0) (by simp) ratio_le_sum_cross)
    rw [hL] at v1 v2
    obtain ⟨nat_index_eq, pair_two_eq_add⟩ := hQ (some (.inr (j, t, α))) O ⟨primrec_snd_unpair, fun i' β => ⟨u1 i' β,
      all j (fun x => ∀ i, ∑ c, L j α i c * δ c x ∈ O) (fun i => by simp) v2 i' β⟩⟩
    refine ⟨fun b => ((α b).1, (α b).2.1), L j α, v1, fun i I => ?_⟩
    have := hs O hO _ nat_index_eq pair_two_eq_add i I
    simp only [M2, shift_odd_indexed_linear_map] at this
    exact this

end ideal_saturation_main_theorems.B
