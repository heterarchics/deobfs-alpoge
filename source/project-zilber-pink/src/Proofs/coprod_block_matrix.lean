import Proofs.automorphic_transfer_hypotheses_3
import Proofs.rational_span_characterization
import Proofs.lie_algebra_group_action

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace automorphic_transfer_framework.L
open Matrix Module almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
open transfer_structure_congruence (probability_x reindex_family_via_equiv_structure_transfer_via_reindexing)
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}

section
variable {α β : Type} {x : vec_2 D.n α} {x' : vec_2 D'.n α}
theorem coprod_map_apply_eq_sum_elim (a) : probability_x e x x' (e a) = Sum.elim x x' a := by simp only [probability_x, Function.comp_apply, Equiv.symm_apply_apply]
theorem coprod_map_apply_inl (a) : probability_x e x x' (e (.inl a)) = x a := coprod_map_apply_eq_sum_elim _
theorem coprod_map_apply_inr (a) : probability_x e x x' (e (.inr a)) = x' a := coprod_map_apply_eq_sum_elim _
variable (e) in
theorem coprod_map_surjective (u : vec_2 E.n α) : ∃ x x', u = probability_x e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), funext fun i => by
    obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [coprod_map_apply_inl, coprod_map_apply_inr]⟩
theorem coprod_map_comp (f : α → β) : f ∘ probability_x e x x' = probability_x e (f ∘ x) (f ∘ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply, coprod_map_apply_inl, coprod_map_apply_inr]
theorem coprod_map_forall_iff (P : α → Prop) : (∀ i, P (probability_x e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  e.surjective.forall.trans (by simp only [Sum.forall, coprod_map_apply_inl, coprod_map_apply_inr])
end
section
variable {R : Type} [CommRing R] {x : vec_2 D.n R} {x' : vec_2 D'.n R} {A : sq_matrix D.n R} {B : sq_matrix D'.n R}
theorem coprod_map_eq_zero_iff : probability_x e x x' = 0 ↔ x = 0 ∧ x' = 0 :=
  funext_iff.trans ((coprod_map_forall_iff (· = 0)).trans (and_congr funext_iff funext_iff).symm)
theorem block_matrix_apply (a b) : reindex_family_via_equiv_structure_transfer_via_reindexing e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  simp only [reindex_family_via_equiv_structure_transfer_via_reindexing, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem block_matrix_mul_vec_equivalence_block_matrix_properties : reindex_family_via_equiv_structure_transfer_via_reindexing e A B *ᵥ probability_x e x x' = probability_x e (A *ᵥ x) (B *ᵥ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, coprod_map_apply_inl, coprod_map_apply_inr, block_matrix_apply, Fintype.sum_sum_type] <;> simp
end
end

section
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {f : Fin D'.n → Fin D.n} {U U' : nat_le_mul_class D.n} {V : nat_le_mul_class D'.n} {y y' y'' w : vec_2 D.n ℝ}
def separating_model_data (D D' : data_bundle_almost_complex_lattice_automorphic) (f : Fin D'.n → Fin D.n) : Prop :=
  ∀ (R : Type) [CommRing R] (a b : vec_2 D.n R), (ad D.L R a *ᵥ b) ∘ f = ad D'.L R (a ∘ f) *ᵥ (b ∘ f)
def make_tuple {n n' : ℕ} (f : Fin n' → Fin n) (V : nat_le_mul_class n') : nat_le_mul_class n := V.comap (LinearMap.funLeft ℚ ℚ f)
theorem mem_comap_iff_comp : w ∈ real_span_lie (make_tuple f V) ↔ w ∘ f ∈ real_span_lie V := by
  simp only [toR_mem_span_toR]; rfl
theorem separating_model_data.sub_2 (h : separating_model_data D D' f) (s : D'.Sub V) : D.Sub (make_tuple f V) := fun a u b v => by
  show (ad D.L ℚ a *ᵥ b) ∘ f ∈ V
  rw [h]; exact s _ u _ v
theorem separating_model_data.top_divides_y0 (h : separating_model_data D D' f) (hy : y ∈ D.X) (s : D'.compatible_tau_lie V (y ∘ f)) : D.compatible_tau_lie (make_tuple f V) y :=
  ⟨hy, h.sub_2 s.2.1, fun a u => mem_comap_iff_comp.2 (by rw [h]; exact s.2.2 _ u)⟩
theorem separating_model_data.pp (h : separating_model_data D D' f) (u : w ∈ D.pp y) : w ∘ f ∈ D'.pp (y ∘ f) := by
  obtain ⟨z, rfl⟩ := u
  exact ⟨z ∘ f, (h ℝ y z).symm⟩
theorem separating_model_data.minimal_sub_object (h : separating_model_data D D' f) (hy : y ∘ f ∈ D'.X) : D.minimal_sub_object y ≤ make_tuple f (D'.minimal_sub_object (y ∘ f)) :=
  sInf_le ⟨h.sub_2 (projection_satisfies_relation hy).2.1, mem_comap_iff_comp.2 (projection_satisfies_relation hy).2.2⟩
theorem dimension_monotone_in_submodule (h : ∀ w ∈ real_span_lie U, w ∈ D.pp y → w ∈ real_span_lie U') : D.product_height U y ≤ D.product_height U' y :=
  Nat.div_le_div_right (Submodule.finrank_mono fun w u => ⟨h w u.1 u.2, u.2⟩)
theorem lie_ideal_monotone (h : U ≤ U') : D.product_height U y ≤ D.product_height U' y := dimension_monotone_in_submodule fun _ u _ => real_span_mono.2 h u
theorem orbit_closure_of_bot {n : ℕ} : real_span_lie (⊥ : nat_le_mul_class n) = ⊥ := le_bot_iff.1 (real_span_le_iff.2 fun x u => by
  rw [(Submodule.mem_bot _).1 u]; exact funext fun _ => Rat.cast_zero)
theorem bot_eq_zero_coproduct_maps_and_lie_subalgebra_structure : D.product_height ⊥ y = 0 := by rw [data_bundle_almost_complex_lattice_automorphic.product_height, orbit_closure_of_bot, bot_inf_eq, finrank_bot]
theorem trivial_submodule_point_properties (h : y ∈ D.X) : D.compatible_tau_lie ⊥ y := ⟨h, fun x _ z u => by rw [(Submodule.mem_bot _).1 u, mulVec_zero]; exact zero_mem _,
  fun x u => by rw [(Submodule.mem_bot _).1 (orbit_closure_of_bot.le (coe_mem_real_span u)), mulVec_zero]; exact zero_mem _⟩
theorem zero_on_trivial_support (h : ∀ w ∈ real_span_lie U, w ∈ D.pp y → w = 0) : D.product_height U y = 0 :=
  Nat.le_zero.1 ((dimension_monotone_in_submodule fun w u v => by rw [h w u v]; exact zero_mem _).trans bot_eq_zero_coproduct_maps_and_lie_subalgebra_structure.le)
theorem antisymm_like (h : D.compatible_tau_lie U y) (h' : D.compatible_tau_lie U' y) (s : U ≤ U') (m : D.product_height U' y ≤ D.product_height U y) (u : w ∈ real_span_lie U') (v : w ∈ D.pp y) : w ∈ real_span_lie U :=
  ((Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (D.pp y) (real_span_mono.2 s)) (by rw [finrank_meet_eq_double_dim h, finrank_meet_eq_double_dim h']; omega)).ge ⟨u, v⟩).1
theorem lie_ideal_kernel_subset (h : U ≤ U') : D.shifted_set U y ⊆ D.shifted_set U' y := fun _ u => ⟨u.1, real_span_mono.2 h u.2⟩
theorem neighborhood_symmetry (h : y ∈ D.X) (u : y' ∈ D.shifted_set U y) : y ∈ D.shifted_set U y' := ⟨h, by simpa using neg_mem u.2⟩

theorem neighborhood_invariant_sum (x : full_theorem_hypotheses) (h : D.compatible_tau_lie U y) (u : y' ∈ D.shifted_set U y) :
    D.sd y' + D.product_height (U ⊓ D.minimal_sub_object y) y = D.sd y + D.product_height (U ⊓ D.minimal_sub_object y') y' := by
  obtain ⟨h', m⟩ := (x.galois_gl_finite_fiber_3 D U y h).1 y' u
  have k : ∀ z, D.compatible_tau_lie U z → D.good_sequence_properties (U ⊔ D.minimal_sub_object z) z ∧ D.product_height (U ⊔ D.minimal_sub_object z) z + D.product_height (U ⊓ D.minimal_sub_object z) z = D.sd z + D.product_height U z := fun z hz => by
    obtain ⟨a, b⟩ := (x.lie_algebra_decomp D U z).2 hz
    refine ⟨a, ?_⟩
    rw [← b, ← (x.le_H_plus_one_times_pi D _ z (inter_simultaneous_diagonalization_lie hz (strong_implies_weak_condition (projection_satisfies_relation hz.1)))).2.2.2.2.2.2.1, data_bundle_almost_complex_lattice_automorphic.slice, complex_span_inf, inf_inf_distrib_right]
    rfl
  have s : ∀ z z', D.compatible_tau_lie U z → z' ∈ D.shifted_set U z → U ⊔ D.minimal_sub_object z' ≤ U ⊔ D.minimal_sub_object z := fun z z' a b => sup_le le_sup_left
    (sInf_le ⟨(k z a).1.2.1, by simpa using add_mem (real_span_mono.2 le_sup_left b.2) (k z a).1.2.2⟩)
  have e := le_antisymm (s _ _ h u) (s _ _ h' (neighborhood_symmetry h.1 u))
  have e' := ((x.galois_gl_finite_fiber_3 D _ y (strong_implies_weak_condition (k y h).1)).1 y' (lie_ideal_kernel_subset le_sup_left u)).2
  have matrix_right_inverse := (k y h).2
  have matrix_left_inverse := (k y' h').2
  rw [e] at matrix_left_inverse
  omega
theorem kernel_membership_and_vanishing {t} (h : y ∈ D.X) (p : transfer_structure_congruence.root_data_structure D U t y) : D.good_sequence_properties (LinearMap.ker (ad D.L ℚ (cast_vec_int_to_rat t)).mulVecLin) y ∧
    D.product_height (U ⊓ LinearMap.ker (ad D.L ℚ (cast_vec_int_to_rat t)).mulVecLin) y = 0 := by
  refine ⟨⟨h, fun a u b v => ?_, toR_mem_span_toR.2 fun φ => ?_⟩, zero_on_trivial_support fun w u v => ?_⟩
  · have u' : ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ a = 0 := u
    have v' : ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ b = 0 := v
    have := congrArg (· *ᵥ b) (ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (cast_vec_int_to_rat t) a)
    simp only [u', ad_zero_simultaneous_diagonalization_lie, zero_mulVec, sub_mulVec, ← mulVec_mulVec, v', mulVec_zero, sub_zero] at this
    exact this.symm
  · show ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ _ = 0
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← ad_map_linear_eq, show ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 from p.2 _ p.1 (ad_self_zero _), neg_eq_zero]
    exact funext fun _ => φ.map_zero
  · have : ad D.L ℝ y *ᵥ w = 0 := ad_real_span_closure (W := ⊥) (U := U ⊓ _) (fun a s => p.2 a s.1 (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]; exact s.2)) w u
    rw [← neg_eq_zero, ← ad_y_squared_neg_one h v, this, mulVec_zero]
theorem stabilizer_measure_vanishes {t} (h : y ∈ D.X) (p : transfer_structure_congruence.root_data_structure D U t y) : D.product_height (U ⊓ D.minimal_sub_object y) y = 0 :=
  Nat.le_zero.1 ((lie_ideal_monotone (inf_le_inf_left _ (sInf_le (kernel_membership_and_vanishing h p).1.2))).trans (kernel_membership_and_vanishing h p).2.le)
theorem neighborhood_point_uniqueness (x : full_theorem_hypotheses) {t} (h : D.compatible_tau_lie U y) (u : y' ∈ D.shifted_set U y) (p : transfer_structure_congruence.root_data_structure D U t y) (p' : transfer_structure_congruence.root_data_structure D U t y') : y' = y := by
  obtain ⟨a, m⟩ := kernel_membership_and_vanishing h.1 p
  have := ((x.galois_gl_finite_fiber_3 D ⊥ y (trivial_submodule_point_properties h.1)).2.1 _ (inter_simultaneous_diagonalization_lie h (strong_implies_weak_condition a)) (lie_ideal_kernel_subset bot_le)).2 (m.trans bot_eq_zero_coproduct_maps_and_lie_subalgebra_structure.symm).le
  exact sub_eq_zero.1 (orbit_closure_of_bot.le (this.ge ⟨u.1, real_span_inf.ge ⟨u.2, sub_mem (kernel_membership_and_vanishing u.1 p').1.2.2 a.2.2⟩⟩).2)
theorem measure_preservation_under_embedding {s : Fin D.n → Fin D'.n} (h : separating_model_data D D' f) (h' : separating_model_data D' D s) (e : ∀ i, f (s i) = i) (hy : y ∈ D.X) (hy' : y ∘ f ∈ D'.X) :
    D'.product_height (V ⊓ D'.minimal_sub_object (y ∘ f)) (y ∘ f) = D.product_height (make_tuple f V ⊓ D.minimal_sub_object y) y := by
  have c : ∀ {R : Type} (a : vec_2 D.n R), (a ∘ f) ∘ s = a := fun a => funext fun i => congrArg a (e i)
  have m : D'.minimal_sub_object (y ∘ f) ≤ LinearMap.eqLocus (LinearMap.funLeft ℚ ℚ (s ∘ f)) LinearMap.id := sInf_le ⟨fun a u b v => by
    have u' : (a ∘ s) ∘ f = a := u
    have v' : (b ∘ s) ∘ f = b := v
    show ((ad D'.L ℚ a *ᵥ b) ∘ s) ∘ f = ad D'.L ℚ a *ᵥ b
    rw [h', h, u', v'], toR_mem_span_toR.2 fun φ => congrArg (· ∘ f) (c (φ ∘ y))⟩
  have m' : real_span_lie (D'.minimal_sub_object (y ∘ f)) ≤ LinearMap.eqLocus (LinearMap.funLeft ℝ ℝ (s ∘ f)) LinearMap.id :=
    real_span_le_iff.2 fun a u => congrArg int_to_rat_coe (m u)
  have k : (real_span_lie (make_tuple f V ⊓ D.minimal_sub_object y) ⊓ D.pp y).map (LinearMap.funLeft ℝ ℝ f) = real_span_lie (V ⊓ D'.minimal_sub_object (y ∘ f)) ⊓ D'.pp (y ∘ f) := by
    rw [real_span_inf, real_span_inf]
    refine le_antisymm ?_ fun w ⟨⟨u, v⟩, p⟩ => ?_
    · rintro _ ⟨w, ⟨⟨u, v⟩, p⟩, rfl⟩
      exact ⟨⟨(mem_comap_iff_comp (f := f)).1 u, (mem_comap_iff_comp (f := f)).1 (real_span_mono.2 (h.minimal_sub_object hy') v)⟩, h.pp p⟩
    · have q : (w ∘ s) ∘ f = w := m' v
      have v' := mem_comap_iff_comp.1 (real_span_mono.2 (h'.minimal_sub_object (by rwa [c])) v)
      have p' := h'.pp p
      rw [c] at v' p'
      exact ⟨w ∘ s, ⟨⟨mem_comap_iff_comp.2 (by rwa [q]), v'⟩, p'⟩, q⟩
  rw [data_bundle_almost_complex_lattice_automorphic.product_height, data_bundle_almost_complex_lattice_automorphic.product_height, ← k, ← (Submodule.equivMapOfInjective _ (fun a b u => by
    rw [← c a, ← c b]; exact congrArg (· ∘ s) u) _).finrank_eq]
variable {E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem projection_recovery {R : Type} (a : vec_2 D.n R) (b : vec_2 D'.n R) : transfer_structure_congruence.probability_x e a b ∘ (e ∘ .inl) = a := funext coprod_map_apply_inl
theorem cross_projection_vanishes {R : Type} (a : vec_2 D.n R) (b : vec_2 D'.n R) : transfer_structure_congruence.probability_x e a b ∘ (e ∘ .inr) = b := funext coprod_map_apply_inr
theorem left_inclusion_is_embedding (h : transfer_structure_congruence.is_product_embedding e) : separating_model_data E D (e ∘ .inl) := fun R _ a b => by
  obtain ⟨a, a', rfl⟩ := coprod_map_surjective e a
  obtain ⟨b, b', rfl⟩ := coprod_map_surjective e b
  rw [h.1, block_matrix_mul_vec_equivalence_block_matrix_properties, projection_recovery, projection_recovery, projection_recovery]
theorem right_inclusion_is_embedding (h : transfer_structure_congruence.is_product_embedding e) : separating_model_data E D' (e ∘ .inr) := fun R _ a b => by
  obtain ⟨a, a', rfl⟩ := coprod_map_surjective e a
  obtain ⟨b, b', rfl⟩ := coprod_map_surjective e b
  rw [h.1, block_matrix_mul_vec_equivalence_block_matrix_properties, cross_projection_vanishes, cross_projection_vanishes, cross_projection_vanishes]
theorem coproduct_with_embedding_is_embedding {f : Fin D.n → Fin D'.n} (h : transfer_structure_congruence.is_product_embedding e) (h' : separating_model_data D' D f) : separating_model_data D' E (transfer_structure_congruence.probability_x e f id) := fun R _ a b => by
  rw [coprod_map_comp, coprod_map_comp, coprod_map_comp, h.1, block_matrix_mul_vec_equivalence_block_matrix_properties, h']; rfl
theorem coproduct_components_determine_zero {w : vec_2 E.n ℝ} (a : w ∘ (e ∘ .inl) = 0) (b : w ∘ (e ∘ .inr) = 0) : w = 0 := by
  obtain ⟨u, v, rfl⟩ := coprod_map_surjective e w
  exact coprod_map_eq_zero_iff.2 ⟨(projection_recovery u v).symm.trans a, (cross_projection_vanishes u v).symm.trans b⟩
end
theorem rank_bound_via_two_maps {n a b : ℕ} {W : Submodule ℝ (vec_2 n ℝ)} {W₁ : Submodule ℝ (vec_2 a ℝ)} {W₂ : Submodule ℝ (vec_2 b ℝ)} (f₁ : vec_2 n ℝ →ₗ[ℝ] vec_2 a ℝ)
    (f₂ : vec_2 n ℝ →ₗ[ℝ] vec_2 b ℝ) (h : ∀ w ∈ W, f₁ w ∈ W₁) (h' : ∀ w ∈ W, f₁ w = 0 → f₂ w ∈ W₂ ∧ (f₂ w = 0 → w = 0)) :
    finrank ℝ W ≤ finrank ℝ W₁ + finrank ℝ W₂ := by
  rw [← (f₁.restrict h).finrank_range_add_finrank_ker]
  refine add_le_add (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective (f := (f₂ ∘ₗ W.subtype ∘ₗ
    (LinearMap.ker (f₁.restrict h)).subtype).codRestrict W₂ fun w => (h' _ w.1.2 (congrArg Subtype.val w.2)).1) ?_)
  exact (injective_iff_map_eq_zero _).2 fun w u => Subtype.ext (Subtype.ext
    ((h' _ w.1.2 (congrArg Subtype.val w.2)).2 (congrArg Subtype.val u)))

section
open matrix_quadratic_form_bounds (triplet_structure matrix_over anti_commutes_with_J anti_commuting_with_J compatible_data symm_implies mobius_transform_matrix_quadratic_form_bounds)
open theta_series_lie_algebra (is_block_upper_triangular submatrix_top_left_sum_type submodule_of_sub zeta_eval_pair poly_q_is p_ne_two_jet_integral_uniqueness central_element delta_i extended_siegel_domain pair_well_formed abs_ev at_5 extend_scalars_submodule_theta_series_lie_algebra)
variable {g r : ℕ} {A A' : matrix_over (g + r) ℚ} {𝔩 𝔨 : matrix_quadratic_form_bounds.Lie (g + r)} {𝔥 : matrix_quadratic_form_bounds.Lie g} {T T' : triplet_structure (g + r)} {𝔲 h_sub : theta_series_lie_algebra.Sub r}
def q_nonneg (g r : ℕ) : matrix_quadratic_form_bounds.Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | is_block_upper_triangular A ∧ submatrix_top_left_sum_type A = 0}
def tower_one_lower_bound (r : ℕ) (𝔥 : matrix_quadratic_form_bounds.Lie g) : matrix_quadratic_form_bounds.Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | is_block_upper_triangular A ∧ submatrix_top_left_sum_type A ∈ 𝔥}
def filter_add_step (𝔩 : matrix_quadratic_form_bounds.Lie (g + r)) : matrix_quadratic_form_bounds.Lie g := LieSubalgebra.lieSpan ℚ _ (submatrix_top_left_sum_type '' (𝔩 : Set (matrix_over (g + r) ℚ)))
theorem project_lie_subalgebra_monotone (h : 𝔩 ≤ 𝔨) : filter_add_step 𝔩 ≤ filter_add_step 𝔨 := LieSubalgebra.lieSpan_mono (Set.image_mono h)
theorem eq_bottom_of : q_nonneg g r = tower_one_lower_bound r ⊥ := by simp only [q_nonneg, tower_one_lower_bound, LieSubalgebra.mem_bot]
theorem bottom_is_zero_coproduct_maps_and_lie_subalgebra_structure (τ : triplet_structure g) : matrix_quadratic_form_bounds.product_height ⊥ τ = 0 := by
  have : matrix_quadratic_form_bounds.real_span_lie (⊥ : matrix_quadratic_form_bounds.Lie g) = ⊥ := Submodule.span_eq_bot.2 (by
    rintro _ ⟨A, u, rfl⟩
    rw [(LieSubalgebra.mem_bot _).1 u]; exact Matrix.map_zero _ Rat.cast_zero)
  rw [matrix_quadratic_form_bounds.product_height, this, bot_inf_eq, finrank_bot]
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
include a
theorem iff_decomposition : is_block_upper_triangular A ↔ ∃ c b v S, anti_commutes_with_J b ∧ S.IsSymm ∧ A = submodule_of_sub c b v S :=
  ⟨fun ⟨u, c, v⟩ => ⟨-c, ((a.l.seminorm_axioms_2 g r).2.1 ℚ A (-c)).1 ⟨u, by simpa using v⟩⟩, fun ⟨c, u⟩ =>
    let k := ((a.l.seminorm_axioms_2 g r).2.1 ℚ A c).2 u; ⟨k.1, -c, k.2⟩⟩
theorem of_eq_b (c : ℚ) b (v : theta_series_lie_algebra.is_product_function g r ℚ) S : submatrix_top_left_sum_type (submodule_of_sub c b v S) = b := ((a.l.seminorm_axioms_2 g r).1 ℚ c c c b b v v S S).2.2.1
theorem implies_projection (h : is_block_upper_triangular A) : anti_commutes_with_J (submatrix_top_left_sum_type A) := by
  obtain ⟨c, b, v, S, u, -, rfl⟩ := (iff_decomposition a).1 h
  rwa [of_eq_b a]
theorem preserves_bracket_on (h : is_block_upper_triangular A) (h' : is_block_upper_triangular A') : submatrix_top_left_sum_type ⁅A, A'⁆ = ⁅submatrix_top_left_sum_type A, submatrix_top_left_sum_type A'⁆ := by
  obtain ⟨c, b, v, S, u, -, rfl⟩ := (iff_decomposition a).1 h
  obtain ⟨c', b', v', S', u', -, rfl⟩ := (iff_decomposition a).1 h'
  rw [Ring.lie_def, ((a.l.seminorm_axioms_2 g r).1 ℚ c c' c b b' v v' S S').2.2.2.2 u u', of_eq_b a, of_eq_b a, of_eq_b a, Ring.lie_def]
theorem mem_iff_and_projection : A ∈ tower_one_lower_bound r 𝔥 ↔ is_block_upper_triangular A ∧ submatrix_top_left_sum_type A ∈ 𝔥 := by
  obtain ⟨𝔭, p, -⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  simp only [tower_one_lower_bound, ← p] at h ⊢
  exact (LieSubalgebra.lieSpan_le (K := ⟨⟨⟨⟨{A | A ∈ 𝔭 ∧ submatrix_top_left_sum_type A ∈ 𝔥}, fun u v => ⟨add_mem u.1 v.1, add_mem u.2 v.2⟩⟩,
    zero_mem _, zero_mem 𝔥⟩, fun c _ u => ⟨𝔭.smul_mem c u.1, 𝔥.smul_mem c u.2⟩⟩, fun u v => ⟨𝔭.lie_mem u.1 v.1, by
      rw [preserves_bracket_on a ((p _).1 u.1) ((p _).1 v.1)]; exact 𝔥.lie_mem u.2 v.2⟩⟩)).2 subset_rfl h
theorem mem_lie_ideal_intersection_iff : A ∈ q_nonneg g r ↔ is_block_upper_triangular A ∧ submatrix_top_left_sum_type A = 0 := by rw [eq_bottom_of, mem_iff_and_projection a, LieSubalgebra.mem_bot]
theorem mem_project_lie_iff_image (p : ∀ A ∈ 𝔩, is_block_upper_triangular A) {b} : b ∈ filter_add_step 𝔩 ↔ ∃ A ∈ 𝔩, submatrix_top_left_sum_type A = b := by
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  exact (LieSubalgebra.lieSpan_le (K := ⟨⟨⟨⟨submatrix_top_left_sum_type '' (𝔩 : Set (matrix_over (g + r) ℚ)), by
    rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩; exact ⟨A + B, add_mem u v, rfl⟩⟩, 0, zero_mem _, rfl⟩, by
    rintro c _ ⟨A, u, rfl⟩; exact ⟨c • A, 𝔩.smul_mem c u, rfl⟩⟩, by
    rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩; exact ⟨⁅A, B⁆, 𝔩.lie_mem u v, preserves_bracket_on a (p _ u) (p _ v)⟩⟩)).2 subset_rfl h
theorem project_lie_is (p : ∀ A ∈ 𝔩, is_block_upper_triangular A) : anti_commuting_with_J (filter_add_step 𝔩) := fun b h => by
  obtain ⟨A, u, rfl⟩ := (mem_project_lie_iff_image a p).1 h
  exact implies_projection a (p A u)
theorem le_h : q_nonneg g r ≤ tower_one_lower_bound r 𝔥 := fun _ h => (mem_iff_and_projection a).2 ⟨((mem_lie_ideal_intersection_iff a).1 h).1, ((mem_lie_ideal_intersection_iff a).1 h).2 ▸ zero_mem _⟩
theorem lie_le_project (p : ∀ A ∈ 𝔩, is_block_upper_triangular A) : 𝔩 ≤ tower_one_lower_bound r (filter_add_step 𝔩) := fun A h => (mem_iff_and_projection a).2 ⟨p A h, (mem_project_lie_iff_image a p).2 ⟨A, h, rfl⟩⟩
theorem sup_lie_eq_project (p : ∀ A ∈ 𝔩, is_block_upper_triangular A) : q_nonneg g r ⊔ 𝔩 = tower_one_lower_bound r (filter_add_step 𝔩) := le_antisymm (sup_le (le_h a) (lie_le_project a p)) fun A h => by
  obtain ⟨B, u, e⟩ := (mem_project_lie_iff_image a p).1 ((mem_iff_and_projection a).1 h).2
  rw [← sub_add_cancel A B]
  exact add_mem (le_sup_left (α := matrix_quadratic_form_bounds.Lie (g + r)) ((mem_lie_ideal_intersection_iff a).2 ⟨((mem_iff_and_projection a).1 (sub_mem h (lie_le_project a p u))).1, sub_eq_zero.2 e.symm⟩))
    (le_sup_right (α := matrix_quadratic_form_bounds.Lie (g + r)) u)
theorem element_in_normalizer_coproduct_maps_and_lie_subalgebra_structure (h : is_block_upper_triangular A) : A ∈ (q_nonneg g r).normalizer := (LieSubalgebra.mem_normalizer_iff _ _).2 fun B u => by
  obtain ⟨u, v⟩ := (mem_lie_ideal_intersection_iff a).1 u
  refine (mem_lie_ideal_intersection_iff a).2 ⟨((mem_iff_and_projection a (𝔥 := ⊤)).1 (LieSubalgebra.lie_mem _ ((mem_iff_and_projection a).2 ⟨h, trivial⟩) ((mem_iff_and_projection a).2 ⟨u, trivial⟩))).1, ?_⟩
  rw [preserves_bracket_on a h u, v, lie_zero]
theorem membership_implies_domination (h : T ∈ extended_siegel_domain g r) : theta_series_lie_algebra.compatible_tau_lie (q_nonneg g r) T :=
  let k := (a.l.orbit_stabilizer_axioms_2 g r).2.2 T h
  (k.2.2.2.1 _ fun _ u => ((mem_lie_ideal_intersection_iff a).1 u).1).2 fun A u => element_in_normalizer_coproduct_maps_and_lie_subalgebra_structure a (k.1.2.1 A u)
theorem term_rooowc : central_element g r ∈ q_nonneg g r :=
  (mem_lie_ideal_intersection_iff a).2 ⟨(iff_decomposition a).2 ⟨1, 0, 0, 0, by simp [anti_commutes_with_J], isSymm_zero, rfl⟩, of_eq_b a _ _ _ _⟩
theorem intersection_preserves_invariants (p : ∀ A ∈ 𝔩, is_block_upper_triangular A) : poly_q_is (𝔩 ⊓ q_nonneg g r) = poly_q_is 𝔩 ∧ p_ne_two_jet_integral_uniqueness (𝔩 ⊓ q_nonneg g r) = p_ne_two_jet_integral_uniqueness 𝔩 := by
  have : ∀ v S, submodule_of_sub 0 0 v S ∈ 𝔩 ⊓ q_nonneg g r ↔ submodule_of_sub 0 0 v S ∈ 𝔩 := fun v S => ⟨fun u => u.1, fun u => ⟨u, (mem_lie_ideal_intersection_iff a).2 ⟨p _ u, of_eq_b a _ _ _ _⟩⟩⟩
  simp only [poly_q_is, p_ne_two_jet_integral_uniqueness, this, and_self]
theorem le_coproduct_maps_and_lie_subalgebra_structure : zeta_eval_pair 𝔩 ≤ filter_add_step 𝔩 := LieSubalgebra.lieSpan_mono fun _ u => ⟨_, u, of_eq_b a _ _ _ _⟩
theorem map_le_self_coproduct_maps_and_lie_subalgebra_structure : filter_add_step (tower_one_lower_bound r 𝔥) ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨A, u, rfl⟩; exact ((mem_iff_and_projection a).1 u).2)
theorem map_eq_self_coproduct_maps_and_lie_subalgebra_structure (h : anti_commuting_with_J 𝔥) : zeta_eval_pair (tower_one_lower_bound r 𝔥) = 𝔥 := le_antisymm ((le_coproduct_maps_and_lie_subalgebra_structure a).trans (map_le_self_coproduct_maps_and_lie_subalgebra_structure a)) fun b u => LieSubalgebra.subset_lieSpan
  ((mem_iff_and_projection a).2 ⟨(iff_decomposition a).2 ⟨0, b, 0, 0, h b u, isSymm_zero, rfl⟩, by rwa [of_eq_b a]⟩)
theorem domination_meet (h : theta_series_lie_algebra.compatible_tau_lie 𝔩 T) (h' : theta_series_lie_algebra.compatible_tau_lie 𝔨 T) : theta_series_lie_algebra.compatible_tau_lie (𝔩 ⊓ 𝔨) T := ((a.l.orbit_topology g r 𝔩 T h).2.2.2.1 𝔨 h').1
theorem dimension_decomposition_coproduct_maps_and_lie_subalgebra_structure (h : theta_series_lie_algebra.compatible_tau_lie 𝔩 T) (w : central_element g r ∈ 𝔩.normalizer) :
    matrix_quadratic_form_bounds.compatible_tau_lie (zeta_eval_pair 𝔩) (delta_i T) ∧ theta_series_lie_algebra.product_height 𝔩 T = theta_series_lie_algebra.product_height (𝔩 ⊓ q_nonneg g r) T + matrix_quadratic_form_bounds.product_height (zeta_eval_pair 𝔩) (delta_i T) := by
  obtain ⟨-, matrix_right_inverse, matrix_left_inverse, -⟩ := a.l.stabilizer_axioms_2 g r T h.1
  obtain ⟨t, -, -, k⟩ := matrix_left_inverse 𝔩 h.2.1 w
  have n := domination_meet a h (membership_implies_domination a h.1)
  have e := ((matrix_left_inverse _ n.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun B u =>
    ⟨(LieSubalgebra.mem_normalizer_iff _ _).1 w B u.1, LieSubalgebra.lie_mem _ (term_rooowc a) u.2⟩)).2.2.2 n).2.2
  have z : zeta_eval_pair (𝔩 ⊓ q_nonneg g r) = ⊥ := le_bot_iff.1 ((le_coproduct_maps_and_lie_subalgebra_structure a).trans ((project_lie_subalgebra_monotone (inf_le_right.trans (le_h a))).trans (map_le_self_coproduct_maps_and_lie_subalgebra_structure a)))
  rw [z, bottom_is_zero_coproduct_maps_and_lie_subalgebra_structure, (intersection_preserves_invariants a h.2.1).1, (intersection_preserves_invariants a h.2.1).2] at e
  have := (k h).2.2
  exact ⟨((matrix_right_inverse _ _ _ t).2.1 (k h).1).1, by omega⟩
theorem map_equivalence_on_set (s : anti_commuting_with_J 𝔥) (h : T ∈ extended_siegel_domain g r) : (theta_series_lie_algebra.good_sequence_properties (tower_one_lower_bound r 𝔥) T ↔ matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (delta_i T)) ∧
    (theta_series_lie_algebra.compatible_tau_lie (tower_one_lower_bound r 𝔥) T → ∀ T' ∈ extended_siegel_domain g r, T' ∈ theta_series_lie_algebra.shifted_set (tower_one_lower_bound r 𝔥) T ↔ delta_i T' ∈ matrix_quadratic_form_bounds.shifted_set 𝔥 (delta_i T)) := by
  have q : ∀ 𝔩 : matrix_quadratic_form_bounds.Lie (g + r), (∀ A ∈ 𝔩, is_block_upper_triangular A) → q_nonneg g r ≤ 𝔩 → ∀ T ∈ extended_siegel_domain g r,
      (theta_series_lie_algebra.good_sequence_properties 𝔩 T ↔ matrix_quadratic_form_bounds.good_sequence_properties (zeta_eval_pair 𝔩) (delta_i T) ∧ abs_ev T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ (poly_q_is (q_nonneg g r)) ∧ at_5 T ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (p_ne_two_jet_integral_uniqueness (q_nonneg g r))) ∧ (theta_series_lie_algebra.compatible_tau_lie 𝔩 T → theta_series_lie_algebra.shifted_set 𝔩 T =
        {T' ∈ extended_siegel_domain g r | delta_i T' ∈ matrix_quadratic_form_bounds.shifted_set (zeta_eval_pair 𝔩) (delta_i T) ∧ abs_ev T' - abs_ev T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ (poly_q_is (q_nonneg g r)) ∧ at_5 T' - at_5 T ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (p_ne_two_jet_integral_uniqueness (q_nonneg g r))}) := by
    intro 𝔩 p s T h
    obtain ⟨-, matrix_right_inverse, matrix_left_inverse, -⟩ := a.l.stabilizer_axioms_2 g r T h
    obtain ⟨t, -, e, k⟩ := matrix_left_inverse 𝔩 p (𝔩.le_normalizer (s (term_rooowc a)))
    rw [← inf_eq_right.2 s, (intersection_preserves_invariants a p).1, (intersection_preserves_invariants a p).2, ← (matrix_right_inverse _ _ _ t).1, ← e (s (term_rooowc a))]
    exact ⟨Iff.rfl, fun n => (k n).2.1⟩
  obtain ⟨𝔭, p, v⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
  have v' := fun T h => ((q 𝔭 (fun A => (p A).1) (fun A u => (p A).2 ((mem_lie_ideal_intersection_iff a).1 u).1) T h).1.1 (v T h).1).2
  obtain ⟨q_bracket_bound, pm_identity⟩ := q (tower_one_lower_bound r 𝔥) (fun A u => ((mem_iff_and_projection a).1 u).1) (le_h a) T h
  rw [map_eq_self_coproduct_maps_and_lie_subalgebra_structure a s] at q_bracket_bound pm_identity
  refine ⟨q_bracket_bound.trans (and_iff_left (v' T h)), fun n T' h' => ?_⟩
  rw [pm_identity n]
  exact ⟨fun u => u.2.1, fun u => ⟨h', u, sub_mem (v' T' h').1 (v' T h).1, sub_mem (v' T' h').2 (v' T h).2⟩⟩
theorem preimage_membership (h : T ∈ extended_siegel_domain g r) (h' : T' ∈ extended_siegel_domain g r) (e : delta_i T' = delta_i T) : T' ∈ theta_series_lie_algebra.shifted_set (q_nonneg g r) T := by
  have n := membership_implies_domination a h
  rw [eq_bottom_of] at n ⊢
  exact ((map_equivalence_on_set a (fun b u => by simp [(LieSubalgebra.mem_bot _).1 u, anti_commutes_with_J]) h).2 n T' h').2 ⟨h'.2, by simp [e]⟩
theorem domination_decomposition (h : theta_series_lie_algebra.compatible_tau_lie 𝔩 T) : matrix_quadratic_form_bounds.compatible_tau_lie (filter_add_step 𝔩) (delta_i T) ∧ theta_series_lie_algebra.product_height 𝔩 T = theta_series_lie_algebra.product_height (𝔩 ⊓ q_nonneg g r) T + matrix_quadratic_form_bounds.product_height (filter_add_step 𝔩) (delta_i T) ∧
    ∀ T' ∈ theta_series_lie_algebra.shifted_set 𝔩 T, delta_i T' ∈ matrix_quadratic_form_bounds.shifted_set (filter_add_step 𝔩) (delta_i T) := by
  have s := project_lie_is a h.2.1
  obtain ⟨n, e⟩ := ((a.l.orbit_topology g r _ T (membership_implies_domination a h.1)).2.2.2.1 𝔩 h).2.2.2.2 fun A u => element_in_normalizer_coproduct_maps_and_lie_subalgebra_structure a (h.2.1 A u)
  rw [sup_lie_eq_project a h.2.1] at n e
  obtain ⟨n', e'⟩ := dimension_decomposition_coproduct_maps_and_lie_subalgebra_structure a n (LieSubalgebra.le_normalizer _ (le_h a (term_rooowc a)))
  rw [map_eq_self_coproduct_maps_and_lie_subalgebra_structure a s] at n' e'
  rw [inf_eq_right.2 (le_h a)] at e'
  rw [inf_comm] at e
  exact ⟨n', by omega, fun T' u => ((map_equivalence_on_set a s h.1).2 n T' u.1).1 (theta_series_lie_algebra.lie_ideal_kernel_subset (lie_le_project a h.2.1) T u)⟩
theorem bounded_and_property (p : ∀ A ∈ pair_well_formed g 𝔲, is_block_upper_triangular A) : pair_well_formed g 𝔲 ≤ q_nonneg g r ∧ theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲 := by
  have k := (a.l.seminorm_axioms_2 g r).2.2.1 𝔲
  refine ⟨fun A u => (mem_lie_ideal_intersection_iff a).2 ⟨p A u, ?_⟩, fun S u => ?_⟩
  · obtain ⟨S, -, rfl⟩ := (k A).1 u
    exact of_eq_b a _ _ _ _
  · obtain ⟨c, b, v, S', -, s, e⟩ := (iff_decomposition a).1 (p _ ((k _).2 ⟨S, u, rfl⟩))
    rwa [(((a.l.seminorm_axioms_2 g r).1 ℚ _ _ c _ _ _ _ _ _).2.1.1 e).2.2.2]
theorem of_eq_coproduct_maps_and_lie_subalgebra_structure (s : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) (h : T ∈ extended_siegel_domain g r) : filter_add_step (theta_series_lie_algebra.combined_lie_algebra 𝔲 T) = matrix_quadratic_form_bounds.minimal_sub_object (delta_i T) := by
  obtain ⟨-, k, -, -, -, k'⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.2 T h
  obtain ⟨m, n, -⟩ := k' 𝔲 s
  obtain ⟨l, l'⟩ := (a.G.f.analytic_coord_subalg_2 g).2.2.2.2 (delta_i T) h.2
  exact le_antisymm ((project_lie_subalgebra_monotone (sup_le (k _ ((map_equivalence_on_set a l.2.1 h).1.2 l).2.2) ((bounded_and_property a n.2.1).1.trans (le_h a)))).trans (map_le_self_coproduct_maps_and_lie_subalgebra_structure a))
    (l' _ ((map_equivalence_on_set a (project_lie_is a m.2.1) h).1.1 (m.up (lie_le_project a m.2.1) fun A u => ((mem_iff_and_projection a).1 u).1)).2.2)
theorem lift (h : T ∈ extended_siegel_domain g r) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    ∃ T', delta_i T' = τ ∧ ∀ 𝔩, theta_series_lie_algebra.compatible_tau_lie 𝔩 T → τ ∈ matrix_quadratic_form_bounds.shifted_set (filter_add_step 𝔩) (delta_i T) → T' ∈ theta_series_lie_algebra.shifted_set 𝔩 T := by
  obtain ⟨v, s, witt_trunc_lift, w⟩ := (a.l.stabilizer_axioms_2 g r T h).1
  obtain ⟨g1, -, g2⟩ := (a.l.symplectic_embedding_axioms_2 g r).1 ℚ
  obtain ⟨c1, c2, -⟩ := a.l.orbit_decomposition_axioms_2 g r
  have q : theta_series_lie_algebra.stabilizes_low_vectors (theta_series_lie_algebra.six_zero_instance 1 v s) := (g1 _).2 ⟨1, one_mem _, v, s, witt_trunc_lift, rfl⟩
  have pc : ∀ A, is_block_upper_triangular A → submatrix_top_left_sum_type (theta_series_lie_algebra.six_zero_instance 1 v s * A * (theta_series_lie_algebra.six_zero_instance 1 v s)⁻¹) = submatrix_top_left_sum_type A := fun A u => by
    obtain ⟨c, b, v', S, u', -, rfl⟩ := (iff_decomposition a).1 u
    rw [(g2 1 (one_mem _) v s).2.2 c b v' S u', mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det q.1), of_eq_b a,
      of_eq_b a, inv_one, mul_one, one_mul]
  have ta : ∀ X ∈ extended_siegel_domain g r, delta_i (mobius_transform_matrix_quadratic_form_bounds (theta_series_lie_algebra.six_zero_instance 1 v s) X) = delta_i X := fun X u => by
    have m := ((a.l.complex_conjugation_axioms_2 g r X u).2.2.2 _ q).1
    have e := (c2 (delta_i X) u.2 (abs_ev X) _ (c1 X u).2.1).2.2.2.2 1 (one_mem _) v s witt_trunc_lift
    rw [show theta_series_lie_algebra.scaled_y0 _ _ _ = X from (c1 X u).1, ((a.G.f.gram_det_bounds g).2.2.1 _).1] at e
    rw [e]
    ext i j
    simp [delta_i, theta_series_lie_algebra.scaled_y0]
  generalize theta_series_lie_algebra.six_zero_instance 1 v s = α at q pc ta w
  obtain ⟨q', -, -, t⟩ := a.l.h_symplectic_axioms g r α q
  have d := SymplecticGroup.symplectic_det q.1
  have m := ((a.l.complex_conjugation_axioms_2 g r T h).2.2.2 _ q).1
  obtain ⟨m', e1, e2, g_inverse_lipschitz, -⟩ := c2 τ hτ (abs_ev (mobius_transform_matrix_quadratic_form_bounds α T)) _ (c1 _ m).2.1
  obtain ⟨m'', -, mu⟩ := (a.l.complex_conjugation_axioms_2 g r _ m').2.2.2 _ q'
  refine ⟨_, by rw [← ta _ m'', ← mu α q, mul_nonsing_inv _ d, ((a.G.f.gram_det_bounds _).2.2.1 _).1, e1], fun 𝔩 n u => ?_⟩
  obtain ⟨coset_elem, c⟩ := (a.G.f.equivariance_axiom _ α q.1).1 𝔩
  obtain ⟨t1, -, t2, -⟩ := (t 𝔩 coset_elem c).2.2 T h
  have n' := t1 n
  have w' := (((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ m).2.2.2.1 coset_elem n'.2.1).1 n' w
  obtain ⟨n0, d0⟩ := dimension_decomposition_coproduct_maps_and_lie_subalgebra_structure a n' w'
  obtain ⟨n1, d1, -⟩ := domination_decomposition a n'
  have monomial_to_poly : ∀ {𝔞 𝔟 : matrix_quadratic_form_bounds.Lie g} τ, 𝔞 ≤ 𝔟 → matrix_quadratic_form_bounds.shifted_set 𝔞 τ ⊆ matrix_quadratic_form_bounds.shifted_set 𝔟 τ := fun τ s _ u => ⟨u.1, Submodule.span_mono (Set.image_mono s) u.2⟩
  have e := (((a.G.f.galois_gl_finite_fiber_2 g _ _ n0).2.2.2.1 _ n1).2 (monomial_to_poly _ (le_coproduct_maps_and_lie_subalgebra_structure a))).2 (by omega)
  have : theta_series_lie_algebra.scaled_y0 τ (abs_ev (mobius_transform_matrix_quadratic_form_bounds α T)) (at_5 (mobius_transform_matrix_quadratic_form_bounds α T)) ∈ theta_series_lie_algebra.shifted_set coset_elem (mobius_transform_matrix_quadratic_form_bounds α T) := by
    rw [(((a.l.stabilizer_axioms_2 g r _ m).2.2.1 coset_elem n'.2.1 w').2.2.2 n').2.1, e, ta T h]
    refine ⟨m', e1.symm ▸ monomial_to_poly _ (LieSubalgebra.lieSpan_mono ?_) u, by simp [e2], by simp [g_inverse_lipschitz]⟩
    rintro _ ⟨A, s, rfl⟩
    exact ⟨_, (c A).1 s, pc A (n.2.1 A s)⟩
  obtain ⟨X, u, e⟩ := t2.ge this
  rwa [← e, ← ((a.l.complex_conjugation_axioms_2 g r X u.1).2.2.2 _ q).2.2 _ q', nonsing_inv_mul _ d, ((a.G.f.gram_det_bounds _).2.2.1 _).1]
theorem exchange_identity (h : theta_series_lie_algebra.compatible_tau_lie 𝔩 T) (w : T' ∈ theta_series_lie_algebra.shifted_set 𝔩 T) (u : pair_well_formed g 𝔲 ≤ 𝔩) (u' : pair_well_formed g h_sub ≤ 𝔩) :
    theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra h_sub T') T' + theta_series_lie_algebra.product_height (𝔩 ⊓ theta_series_lie_algebra.combined_lie_algebra 𝔲 T) T = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra 𝔲 T) T + theta_series_lie_algebra.product_height (𝔩 ⊓ theta_series_lie_algebra.combined_lie_algebra h_sub T') T' := by
  obtain ⟨h', e, m⟩ := (a.l.orbit_topology g r 𝔩 T h).2.1 T' w
  have k : ∀ 𝔲 T, theta_series_lie_algebra.compatible_tau_lie 𝔩 T → pair_well_formed g 𝔲 ≤ 𝔩 → theta_series_lie_algebra.good_sequence_properties (𝔩 ⊔ theta_series_lie_algebra.combined_lie_algebra 𝔲 T) T ∧
      theta_series_lie_algebra.product_height (𝔩 ⊔ theta_series_lie_algebra.combined_lie_algebra 𝔲 T) T + theta_series_lie_algebra.product_height (𝔩 ⊓ theta_series_lie_algebra.combined_lie_algebra 𝔲 T) T = theta_series_lie_algebra.product_height 𝔩 T + theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra 𝔲 T) T := fun 𝔲 T h u => by
    obtain ⟨-, -, -, k, -, k'⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.2 T h.1
    have m := (k' 𝔲 (bounded_and_property a fun A s => h.2.1 A (u s)).2).1
    have := ((a.l.orbit_topology g r 𝔩 T h).2.2.2.1 _ (m.top_divides_y0 a.l)).2.2.2.2 (sup_le ((k 𝔩 h.2.1).1 h) (u.trans 𝔩.le_normalizer))
    exact ⟨m.up le_sup_right this.1.2.1, this.2⟩
  obtain ⟨b, matrix_right_inverse⟩ := k 𝔲 T h u
  obtain ⟨b', matrix_left_inverse⟩ := k h_sub T' h' u'
  have c := b.kernel_membership_iff_stability.1 (theta_series_lie_algebra.lie_ideal_kernel_subset le_sup_left _ w)
  have c' := b'.kernel_membership_iff_stability.1 (theta_series_lie_algebra.lie_ideal_kernel_subset le_sup_left _ (e.ge (theta_series_lie_algebra.y_in 𝔩 h.1)))
  rw [show 𝔩 ⊔ theta_series_lie_algebra.combined_lie_algebra h_sub T' = 𝔩 ⊔ theta_series_lie_algebra.combined_lie_algebra 𝔲 T from le_antisymm (sup_le le_sup_left (sup_le (c.point_stabilizer_le_submodule a.l) (u'.trans le_sup_left)))
    (sup_le le_sup_left (sup_le (c'.point_stabilizer_le_submodule a.l) (u.trans le_sup_left))), b.rank_formula_two_times_dim a.l c] at matrix_left_inverse
  omega
end

section
open matrix_quadratic_form_bounds (triplet_structure)
open theta_series_lie_algebra (is_block_upper_triangular delta_i extended_siegel_domain pair_well_formed)
open augmented_filter_structure
variable {g r : ℕ} {B : augmented_filter_structure g} {𝔩 𝔨 : matrix_quadratic_form_bounds.Lie (g + r)} {T T' : triplet_structure (g + r)} {𝔲 h_sub : theta_series_lie_algebra.Sub r} {l k : B.L r} {x z : B.P r}
def p_is_unit (B : augmented_filter_structure g) (𝔩 : matrix_quadratic_form_bounds.Lie (g + r)) : nat_le_mul_class B.transfer_structure_transfer_structure_and_integral_closure.n := (filter_add_step 𝔩).toSubmodule.comap B.ρ
def p_lifts_to_ring (l : B.L r) : nat_le_mul_class B.E.n := l.2 ⊓ make_tuple (B.e ∘ .inl) (p_is_unit B l.1)
theorem monotone_coproduct_maps_and_lie_subalgebra_structure_3 (h : 𝔩 ≤ 𝔨) : p_is_unit B 𝔩 ≤ p_is_unit B 𝔨 := fun _ u => project_lie_subalgebra_monotone h u
theorem l_component_monotone (h : l ≤ k) : p_lifts_to_ring l ≤ p_lifts_to_ring k := inf_le_inf h.2 fun _ u => monotone_coproduct_maps_and_lie_subalgebra_structure_3 h.1 u
theorem compose_inl_eq_pi : B.shifted_value x ∘ (B.e ∘ .inl) = B.π (delta_i x.1) := projection_recovery _ _
theorem pi_in_X (h : T ∈ extended_siegel_domain g r) : B.π (delta_i T) ∈ B.transfer_structure_transfer_structure_and_integral_closure.X := B.pi_single_one_degree_bound.2.2.2.2.1.mapsTo h.2
theorem maps_into_E_X (h : x ∈ B.X r) : B.shifted_value x ∈ B.E.X := (B.prod_card_bound.2.1 _ _).2 ⟨pi_in_X h.1, h.2⟩
theorem membership_X_r_iff (h : x.1 ∈ extended_siegel_domain g r) (h' : B.shifted_value x ∈ B.E.X) : x ∈ B.X r := ⟨h, ((B.prod_card_bound.2.1 _ _).1 h').2⟩
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
include a
theorem rank_formula_two_times_dim (p : ∀ A ∈ l.1, is_block_upper_triangular A) : product_height l x = theta_series_lie_algebra.product_height (l.1 ⊓ q_nonneg g r) x.1 + B.E.product_height (p_lifts_to_ring l) (B.shifted_value x) := by
  rw [product_height, p_lifts_to_ring, ← Submodule.span_eq (make_tuple _ _)]
  exact congrArg (fun S => _ + B.E.product_height (l.2 ⊓ Submodule.span ℚ S) (B.shifted_value x)) (Set.ext fun _ => (mem_project_lie_iff_image a p).symm)
theorem constant_on_fiber_coproduct_maps_and_lie_subalgebra_structure (h : theta_series_lie_algebra.compatible_tau_lie 𝔩 T) (w : T' ∈ theta_series_lie_algebra.shifted_set 𝔩 T) : theta_series_lie_algebra.product_height (𝔩 ⊓ q_nonneg g r) T' = theta_series_lie_algebra.product_height (𝔩 ⊓ q_nonneg g r) T := by
  obtain ⟨h', -, m⟩ := (a.l.orbit_topology g r 𝔩 T h).2.1 T' w
  obtain ⟨n, e, s⟩ := domination_decomposition a h
  have e' := (domination_decomposition a h').2.1
  have := ((a.G.f.galois_gl_finite_fiber_2 g _ _ n).2.1 _ (s T' w)).2.2
  omega
theorem holds_for_section (s : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) (h : T ∈ extended_siegel_domain g r) : theta_series_lie_algebra.good_sequence_properties (theta_series_lie_algebra.combined_lie_algebra 𝔲 T) T := (((a.l.orbit_stabilizer_axioms_2 g r).2.2 T h).2.2.2.2.2 𝔲 s).1
theorem inf_fiber_intersection (h : compatible_tau_lie l x) (h' : compatible_tau_lie k x) : compatible_tau_lie (l ⊓ k) x ∧ shifted_set (l ⊓ k) x = shifted_set l x ∩ shifted_set k x := by
  obtain ⟨n, e, -⟩ := (a.l.orbit_topology g r _ _ h.1).2.2.2.1 _ h'.1
  exact ⟨⟨n, inter_simultaneous_diagonalization_lie h.2 h'.2⟩, Set.ext fun z => ⟨fun u => ⟨⟨(e.le u.1).1, lie_ideal_kernel_subset inf_le_left u.2⟩, (e.le u.1).2,
    lie_ideal_kernel_subset inf_le_right u.2⟩, fun u => ⟨e.ge ⟨u.1.1, u.2.1⟩, u.1.2.1, real_span_inf.ge ⟨u.1.2.2, u.2.2.2⟩⟩⟩⟩
variable (d : submodule_correspondence_property)
include d
theorem split_pi_fiber (h : theta_series_lie_algebra.compatible_tau_lie 𝔩 T) : B.transfer_structure_transfer_structure_and_integral_closure.compatible_tau_lie (p_is_unit B 𝔩) (B.π (delta_i T)) ∧
    theta_series_lie_algebra.product_height 𝔩 T = theta_series_lie_algebra.product_height (𝔩 ⊓ q_nonneg g r) T + B.transfer_structure_transfer_structure_and_integral_closure.product_height (p_is_unit B 𝔩) (B.π (delta_i T)) ∧
    ∀ T' ∈ theta_series_lie_algebra.shifted_set 𝔩 T, B.π (delta_i T') ∈ B.transfer_structure_transfer_structure_and_integral_closure.shifted_set (p_is_unit B 𝔩) (B.π (delta_i T)) := by
  obtain ⟨n, e, s⟩ := domination_decomposition a h
  obtain ⟨d1, d2, d3⟩ := ((d g _ _ _ B.pi_single_one_degree_bound).2 _ n.1).2 _ n.2.1
  exact ⟨d1.1 n, e.trans (congrArg _ d3), fun T' u => d2.le ⟨_, s T' u, rfl⟩⟩
theorem section_eq_pi (s : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) (h : T ∈ extended_siegel_domain g r) : p_is_unit B (theta_series_lie_algebra.combined_lie_algebra 𝔲 T) = B.transfer_structure_transfer_structure_and_integral_closure.minimal_sub_object (B.π (delta_i T)) := by
  rw [p_is_unit, of_eq_coproduct_maps_and_lie_subalgebra_structure a s h, ((d g _ _ _ B.pi_single_one_degree_bound).2 (delta_i T) h.2).1]
theorem surjective_lift_with_fiber_property (h : T ∈ extended_siegel_domain g r) {y} (hy : y ∈ B.transfer_structure_transfer_structure_and_integral_closure.X) :
    ∃ T', B.π (delta_i T') = y ∧ ∀ 𝔩, theta_series_lie_algebra.compatible_tau_lie 𝔩 T → y ∈ B.transfer_structure_transfer_structure_and_integral_closure.shifted_set (p_is_unit B 𝔩) (B.π (delta_i T)) → T' ∈ theta_series_lie_algebra.shifted_set 𝔩 T := by
  obtain ⟨τ, s, rfl⟩ := B.pi_single_one_degree_bound.2.2.2.2.1.surjOn hy
  obtain ⟨T', rfl, k⟩ := lift a h s
  refine ⟨T', rfl, fun 𝔩 n u => k 𝔩 n ?_⟩
  obtain ⟨τ, v, e⟩ := (((d g _ _ _ B.pi_single_one_degree_bound).2 (delta_i T) h.2).2 _ (project_lie_is a n.2.1)).2.1.ge u
  rwa [← B.pi_single_one_degree_bound.2.2.2.2.1.injOn v.1 s e]
theorem E_fiber_correspondence (h : compatible_tau_lie l x) : B.E.compatible_tau_lie (p_lifts_to_ring l) (B.shifted_value x) ∧ (∀ z ∈ shifted_set l x, B.shifted_value z ∈ B.E.shifted_set (p_lifts_to_ring l) (B.shifted_value x)) ∧
    ∀ y ∈ B.E.shifted_set (p_lifts_to_ring l) (B.shifted_value x), ∃ z ∈ shifted_set l x, B.shifted_value z = y := by
  obtain ⟨n, -, s⟩ := split_pi_fiber (B := B) a d h.1
  refine ⟨inter_simultaneous_diagonalization_lie h.2 ((left_inclusion_is_embedding B.prod_card_bound).top_divides_y0 h.2.1 (by rwa [compose_inl_eq_pi])), fun z u => ⟨u.2.1, real_span_inf.ge ⟨u.2.2, mem_comap_iff_comp.2 ?_⟩⟩, fun y u => ?_⟩
  · rw [Pi.sub_comp, compose_inl_eq_pi, compose_inl_eq_pi]; exact (s _ u.1).2
  · obtain ⟨y, y', rfl⟩ := coprod_map_surjective B.e y
    have v := ((B.prod_card_bound.2.1 _ _).1 u.1).1
    obtain ⟨T', rfl, k⟩ := surjective_lift_with_fiber_property a d h.1.1 v
    have w := mem_comap_iff_comp.1 (real_span_inf.le u.2).2
    rw [Pi.sub_comp, compose_inl_eq_pi, projection_recovery] at w
    exact ⟨(T', y'), ⟨k _ h.1 ⟨v, w⟩, lie_ideal_kernel_subset inf_le_left u⟩, rfl⟩
theorem section_decomposition_coproduct_maps_and_lie_subalgebra_structure (s : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) (h : x ∈ B.X r) : product_height (combined_lie_algebra 𝔲 x) x = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra 𝔲 x.1 ⊓ q_nonneg g r) x.1 + B.E.sd (B.shifted_value x) := by
  have := (left_inclusion_is_embedding B.prod_card_bound).minimal_sub_object (y := B.shifted_value x) (compose_inl_eq_pi (x := x) ▸ pi_in_X h.1)
  rw [compose_inl_eq_pi, ← section_eq_pi a d s h.1] at this
  rw [rank_formula_two_times_dim a (holds_for_section a s h.1).2.1, show p_lifts_to_ring (combined_lie_algebra 𝔲 x) = B.E.minimal_sub_object (B.shifted_value x) from inf_eq_left.2 this]
  rfl
variable (y : full_theorem_hypotheses)
include y
theorem measure_inf_distributes_over_projection (h : theta_series_lie_algebra.compatible_tau_lie 𝔩 T) (h' : theta_series_lie_algebra.compatible_tau_lie 𝔨 T) :
    B.transfer_structure_transfer_structure_and_integral_closure.product_height (p_is_unit B (𝔩 ⊓ 𝔨)) (B.π (delta_i T)) = B.transfer_structure_transfer_structure_and_integral_closure.product_height (p_is_unit B 𝔩 ⊓ p_is_unit B 𝔨) (B.π (delta_i T)) := by
  obtain ⟨n, e, -⟩ := (a.l.orbit_topology g r _ _ h).2.2.2.1 _ h'
  obtain ⟨n', -, s⟩ := split_pi_fiber (B := B) a d n
  refine le_antisymm (lie_ideal_monotone (le_inf (monotone_coproduct_maps_and_lie_subalgebra_structure_3 inf_le_left) (monotone_coproduct_maps_and_lie_subalgebra_structure_3 inf_le_right)))
    ((y.galois_gl_finite_fiber_3 _ _ _ (inter_simultaneous_diagonalization_lie (split_pi_fiber a d h).1 (split_pi_fiber a d h').1)).2.1 _ n' fun v u => ?_).1
  obtain ⟨T', rfl, k⟩ := surjective_lift_with_fiber_property a d h.1 u.1
  exact s T' (e.ge ⟨k _ h (lie_ideal_kernel_subset inf_le_left u), k _ h' (lie_ideal_kernel_subset inf_le_right u)⟩)
theorem measure_decomposition_with_intersection (h : theta_series_lie_algebra.compatible_tau_lie 𝔩 T) (s : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) : theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra 𝔲 T) T = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra 𝔲 T ⊓ q_nonneg g r) T + B.transfer_structure_transfer_structure_and_integral_closure.sd (B.π (delta_i T)) ∧
    theta_series_lie_algebra.product_height (𝔩 ⊓ theta_series_lie_algebra.combined_lie_algebra 𝔲 T) T = theta_series_lie_algebra.product_height (𝔩 ⊓ theta_series_lie_algebra.combined_lie_algebra 𝔲 T ⊓ q_nonneg g r) T + B.transfer_structure_transfer_structure_and_integral_closure.product_height (p_is_unit B 𝔩 ⊓ B.transfer_structure_transfer_structure_and_integral_closure.minimal_sub_object (B.π (delta_i T))) (B.π (delta_i T)) := by
  have m := (holds_for_section a s h.1).top_divides_y0 a.l
  rw [data_bundle_almost_complex_lattice_automorphic.sd, ← section_eq_pi a d s h.1, ← measure_inf_distributes_over_projection a d y h m]
  exact ⟨(split_pi_fiber a d m).2.1, (split_pi_fiber a d (domination_meet a h m)).2.1⟩
theorem measure_cross_exchange_identity (B : augmented_filter_structure g) (h : theta_series_lie_algebra.compatible_tau_lie 𝔩 T) (w : T' ∈ theta_series_lie_algebra.shifted_set 𝔩 T) (u : pair_well_formed g 𝔲 ≤ 𝔩) (u' : pair_well_formed g h_sub ≤ 𝔩) :
    theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra h_sub T' ⊓ q_nonneg g r) T' + theta_series_lie_algebra.product_height (𝔩 ⊓ theta_series_lie_algebra.combined_lie_algebra 𝔲 T ⊓ q_nonneg g r) T =
      theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra 𝔲 T ⊓ q_nonneg g r) T + theta_series_lie_algebra.product_height (𝔩 ⊓ theta_series_lie_algebra.combined_lie_algebra h_sub T' ⊓ q_nonneg g r) T' := by
  obtain ⟨n, -, s⟩ := split_pi_fiber (B := B) a d h
  have e1 := exchange_identity a h w u u'
  have e2 := neighborhood_invariant_sum y n (s T' w)
  have g_inverse_lipschitz := measure_decomposition_with_intersection (B := B) a d y h (bounded_and_property a fun A v => h.2.1 A (u v)).2
  have eventually_property_c_at_top := measure_decomposition_with_intersection (B := B) a d y ((a.l.orbit_topology g r 𝔩 T h).2.1 T' w).1 (bounded_and_property a fun A v => h.2.1 A (u' v)).2
  omega
end
open augmented_filter_structure

theorem dimension_and_lattice_properties_from_hypotheses (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (d : submodule_correspondence_property) : dimension_and_lattice_properties := fun g r B => by
  refine ⟨fun 𝔲 s x h => ?_, fun l x => ⟨fun h => ⟨⟨h.1.top_divides_y0 a.l, strong_implies_weak_condition h.2⟩, fun z => and_congr h.1.kernel_membership_iff_stability
    ⟨fun u => ⟨u.1, h.2.2.1, by simpa using add_mem u.2 h.2.2.2⟩, fun u => ⟨u.1, sub_mem u.2.2 h.2.2.2⟩⟩⟩, fun h =>
    ⟨⟨theta_series_lie_algebra.y_in _ h.1.1, h.2.1, by simp⟩, fun z u => membership_X_r_iff u.1.1 u.2.1, fun z u => ?_, fun k h' => ?_⟩⟩⟩
  · obtain ⟨m, n, e, -⟩ := ((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ h.1).2.2.2.2.2 𝔲 s
    refine ⟨⟨m, projection_satisfies_relation (maps_into_E_X h)⟩, ⟨n, trivial_submodule_point_properties (maps_into_E_X h)⟩, ?_, ?_⟩
    · rw [rank_formula_two_times_dim a n.2.1, p_lifts_to_ring, bot_inf_eq, bot_eq_zero_coproduct_maps_and_lie_subalgebra_structure, inf_eq_left.2 (bounded_and_property a n.2.1).1]; exact e
    · rw [section_decomposition_coproduct_maps_and_lie_subalgebra_structure a d s h, (domination_decomposition a (m.top_divides_y0 a.l)).2.1, of_eq_coproduct_maps_and_lie_subalgebra_structure a s h.1, matrix_quadratic_form_bounds.sd]; omega
  · obtain ⟨n, e, -⟩ := (a.l.orbit_topology g r _ _ h.1).2.1 _ u.1
    obtain ⟨f1, f2, -⟩ := E_fiber_correspondence a d h
    have m := ((y.galois_gl_finite_fiber_3 _ _ _ f1).1 _ (f2 z u)).2
    have m' := constant_on_fiber_coproduct_maps_and_lie_subalgebra_structure a h.1 u.1
    refine ⟨⟨n, ((y.galois_gl_finite_fiber_3 _ _ _ h.2).1 _ u.2).1⟩, Set.ext fun w => and_congr (by rw [e]) (and_congr_right fun _ =>
      ⟨fun v => by simpa using add_mem v u.2.2, fun v => by simpa using sub_mem v u.2.2⟩),
      by rw [rank_formula_two_times_dim a h.1.2.1, rank_formula_two_times_dim a h.1.2.1, m, m'], fun 𝔲 v => ?_⟩
    have s := (bounded_and_property a fun A t => h.1.2.1 A (v t)).2
    rw [section_decomposition_coproduct_maps_and_lie_subalgebra_structure a d s (membership_X_r_iff u.1.1 u.2.1), section_decomposition_coproduct_maps_and_lie_subalgebra_structure a d s (membership_X_r_iff h.1.1 h.2.1), rank_formula_two_times_dim a h.1.2.1,
      rank_formula_two_times_dim a (l := l ⊓ combined_lie_algebra 𝔲 x) fun A t => h.1.2.1 A t.1]
    have e1 : _ + theta_series_lie_algebra.product_height ((l ⊓ combined_lie_algebra 𝔲 x).1 ⊓ q_nonneg g r) x.1 = _ := measure_cross_exchange_identity a d y B h.1 u.1 v v
    have e2 := neighborhood_invariant_sum y f1 (f2 z u)
    have g_inverse_lipschitz := theta_series_lie_algebra.lie_ideal_monotone (inf_le_inf_right (q_nonneg g r) (inf_le_left (a := l.1) (b := theta_series_lie_algebra.combined_lie_algebra 𝔲 z.1))) z.1
    have eventually_property_c_at_top := lie_ideal_monotone (y := B.shifted_value z) (inf_le_left (a := p_lifts_to_ring l) (b := B.E.minimal_sub_object (B.shifted_value z)))
    have bounded_height_and_index_main_implication : B.E.product_height (p_lifts_to_ring (l ⊓ combined_lie_algebra 𝔲 x)) (B.shifted_value x) ≤ B.E.product_height (p_lifts_to_ring l ⊓ B.E.minimal_sub_object (B.shifted_value x)) (B.shifted_value x) :=
      lie_ideal_monotone (le_inf (l_component_monotone inf_le_left) fun _ t => t.1.2)
    omega
  · obtain ⟨n, e⟩ := inf_fiber_intersection a h h'
    obtain ⟨f1, f2, l_fixes_vector_c⟩ := E_fiber_correspondence a d h
    obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := E_fiber_correspondence a d n
    have e1 : theta_series_lie_algebra.product_height ((l ⊓ k).1 ⊓ q_nonneg g r) x.1 ≤ _ := theta_series_lie_algebra.lie_ideal_monotone (inf_le_inf_right (q_nonneg g r) (inf_le_left (a := l.1) (b := k.1))) x.1
    have e2 := lie_ideal_monotone (y := B.shifted_value x) (l_component_monotone (inf_le_left (a := l) (b := k)))
    have q : ∀ T, theta_series_lie_algebra.compatible_tau_lie l.1 T → theta_series_lie_algebra.compatible_tau_lie k.1 T → (theta_series_lie_algebra.shifted_set l.1 T ∩ theta_series_lie_algebra.shifted_set (q_nonneg g r) T ⊆ theta_series_lie_algebra.shifted_set k.1 T ↔
        theta_series_lie_algebra.product_height (l.1 ⊓ q_nonneg g r) T ≤ theta_series_lie_algebra.product_height ((l ⊓ k).1 ⊓ q_nonneg g r) T) := fun T s t => by
      obtain ⟨s', e, -⟩ := (a.l.orbit_topology g r _ _ s).2.2.2.1 _ (membership_implies_domination a s.1)
      rw [← e, ((a.l.orbit_topology g r _ _ s').2.2.2.1 _ t).2.2.2.1, inf_right_comm]; rfl
    rw [rank_formula_two_times_dim a h.1.2.1, rank_formula_two_times_dim a n.1.2.1]
    refine ⟨n, e, by omega, fun s => add_le_add ((q _ h.1 h'.1).1 fun T u => (@s (T, x.2) ⟨u.1, ?_⟩).1)
      ((y.galois_gl_finite_fiber_3 _ _ _ f1).2.1 _ g1 fun v u => ?_).1, fun s z u => ?_⟩
    · have := ((split_pi_fiber (B := B) a d (membership_implies_domination a h.1.1)).2.2 T u.2).2
      rw [show p_is_unit B (q_nonneg g r) = ⊥ from le_bot_iff.1 fun b t => B.pi_single_one_degree_bound.1 (((LieSubalgebra.mem_bot _).1
        (map_le_self_coproduct_maps_and_lie_subalgebra_structure a (project_lie_subalgebra_monotone (le_h a) t))).trans B.ρ.map_zero.symm), orbit_closure_of_bot] at this
      rw [show B.shifted_value (T, x.2) = B.shifted_value x from congrArg (transfer_structure_congruence.probability_x B.e · x.2) (sub_eq_zero.1 this)]
      exact ⟨h.2.1, by simp⟩
    · obtain ⟨z, t, rfl⟩ := l_fixes_vector_c v u
      exact g2 z (e.ge ⟨t, s t⟩)
    · have v := (((y.galois_gl_finite_fiber_3 _ _ _ g1).2.1 _ f1 (lie_ideal_kernel_subset (l_component_monotone inf_le_left))).2 (by omega)).ge (f2 z u)
      obtain ⟨w, t, c⟩ := eta2_over_eta3_cubed _ v
      obtain ⟨t1, t2⟩ := e.le t
      obtain ⟨n1, c1, -⟩ := (a.l.orbit_topology g r _ _ h.1).2.1 _ t1.1
      obtain ⟨shift_two, c2, -⟩ := (a.l.orbit_topology g r _ _ h'.1).2.1 _ t2.1
      refine ⟨c2.le ((q _ n1 shift_two).2 (by rw [constant_on_fiber_coproduct_maps_and_lie_subalgebra_structure a h.1 t1.1, constant_on_fiber_coproduct_maps_and_lie_subalgebra_structure a n.1 t.1]; omega) ⟨c1.ge u.1, preimage_membership a t.1.1 u.1.1
        (B.pi_single_one_degree_bound.2.2.2.2.1.injOn u.1.1.2 t.1.1.2 ?_)⟩), c ▸ t2.2⟩
      exact compose_inl_eq_pi.symm.trans (c ▸ compose_inl_eq_pi)

theorem sublattice_dimension_bound_from_hypotheses (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (d : submodule_correspondence_property) : sublattice_dimension_bound := fun g r B l x k h e => by
  have e' : ∀ w, w ∈ real_span_lie k ↔ transfer_structure_congruence.probability_x B.e 0 w ∈ real_span_lie l.2 := fun w => by
    simp only [toR_mem_span_toR, e, coprod_map_comp, show ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ (0 : vec_2 B.transfer_structure_transfer_structure_and_integral_closure.n ℝ) = 0 from fun φ => funext fun _ => φ.map_zero]
  have n : B.D.compatible_tau_lie k x.2 := ⟨(membership_X_r_iff h.1.1 h.2.1).2, fun b u c v => (e _).2 (by
    simpa only [B.prod_card_bound.1, block_matrix_mul_vec_equivalence_block_matrix_properties, mulVec_zero] using h.2.2.1 _ ((e b).1 u) _ ((e c).1 v)), fun b u => (e' _).2 (by
    simpa only [shifted_value, B.prod_card_bound.1, block_matrix_mul_vec_equivalence_block_matrix_properties, mulVec_zero] using ad_real_span_closure h.2.2.2 _ ((e' _).1 (coe_mem_real_span u)))⟩
  obtain ⟨n', m, -⟩ := split_pi_fiber (B := B) a d h.1
  have := rank_bound_via_two_maps (W := real_span_lie (p_lifts_to_ring l) ⊓ B.E.pp (B.shifted_value x)) (W₁ := real_span_lie (p_is_unit B l.1) ⊓ B.transfer_structure_transfer_structure_and_integral_closure.pp (B.π (theta_series_lie_algebra.delta_i x.1))) (W₂ := real_span_lie k ⊓ B.D.pp x.2)
    (LinearMap.funLeft ℝ ℝ (B.e ∘ .inl)) (LinearMap.funLeft ℝ ℝ (B.e ∘ .inr))
    (fun w u => ⟨(mem_comap_iff_comp (w := w)).1 (real_span_inf.le u.1).2, compose_inl_eq_pi (x := x) ▸ (left_inclusion_is_embedding B.prod_card_bound).pp u.2⟩) fun w u v => ⟨by
      obtain ⟨b, c, rfl⟩ := coprod_map_surjective B.e w
      obtain rfl : b = 0 := (projection_recovery b c).symm.trans v
      have := (right_inclusion_is_embedding B.prod_card_bound).pp u.2
      rw [shifted_value, cross_projection_vanishes, cross_projection_vanishes] at this
      show transfer_structure_congruence.probability_x B.e 0 c ∘ (B.e ∘ .inr) ∈ _
      rw [cross_projection_vanishes]; exact ⟨(e' c).2 (real_span_inf.le u.1).1, this⟩, coproduct_components_determine_zero v⟩
  rw [finrank_meet_eq_double_dim (E_fiber_correspondence a d h).1, finrank_meet_eq_double_dim n', finrank_meet_eq_double_dim n] at this
  exact ⟨n, by rw [rank_formula_two_times_dim a h.1.2.1]; omega⟩

theorem bounded_lattice_enumeration_from_hypotheses (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) : bounded_lattice_enumeration := fun g r B => by
  obtain ⟨m1, double_poly_map, -⟩ := a.l.approx_eigen_valuation g r
  refine ⟨fun l x h => ?_, fun P c₀ c N p => ?_⟩
  · obtain ⟨N, u⟩ := m1 l.1
    obtain ⟨N', v⟩ := (y.le_H_plus_one_times_pi _ _ _ h.2).1
    exact ⟨max N N', theta_series_lie_algebra.counting_function_monotone_in_k u (le_max_left _ _), N', le_max_right _ _, v⟩
  · obtain ⟨𝒩, f, k⟩ := double_poly_map c N p
    refine ⟨𝒩 ×ˢ ⋃ N' ∈ Set.Iic N, {U | B.E.valuation_divisibility_property_bounded_integer_matrix_constructions U N' ∧ ∃ y, B.E.approximable_by_witness P c y ∧ B.E.compatible_tau_lie U y},
      f.prod ((Set.finite_Iic N).biUnion fun N' _ => y.find _ P c N' p), fun l x u ⟨s, N', s', t⟩ => ?_⟩
    obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := k l.1 x.1 u.1 s
    refine ⟨fun h => ⟨matrix_right_inverse h.1, Set.mem_biUnion s' ⟨t, _, u.2.2, strong_implies_weak_condition h.2⟩⟩, fun h => ?_⟩
    obtain ⟨𝔩, v1, v2, v3, bound_g_by_beta_J⟩ := matrix_left_inverse h.1
    exact ⟨(𝔩, l.2), ⟨v1, Set.mem_biUnion s' ⟨t, _, u.2.2, h.2⟩⟩, v2, rfl, ⟨v3, h.2⟩, bound_g_by_beta_J⟩

theorem extension_compatibility_property_from_hypotheses (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (d : submodule_correspondence_property) : extension_compatibility_property := by
  rintro g r B E' e' h l 𝔮 h_lie_subalgebra 𝔲 theta_series_sub t x ⟨T', y'⟩ s u q ⟨n, w, q', w', p⟩
  change vec_2 B.E.n ℝ at y'
  dsimp only at w q' w' p
  have shift_two := ((y.galois_gl_finite_fiber_3 _ _ _ n.2).1 _ w').1
  have total_scale := stabilizer_measure_vanishes w'.1 p
  refine ⟨?_, (neighborhood_invariant_sum y n.2 w').trans (by rw [total_scale, add_zero]), fun x'' v =>
    neighborhood_point_uniqueness y shift_two ⟨v.2.2.2.1.1, by simpa using sub_mem v.2.2.2.1.2 w'.2⟩ p v.2.2.2.2⟩
  have u₁ := s.le.2.2.2.trans inf_le_right
  obtain ⟨c₁, s₁⟩ := bounded_and_property a fun A v => n.1.2.1 A (u₁ v)
  have s₀ := (bounded_and_property a fun A v => n.1.2.1 A (u v)).2
  have n1 := ((a.l.orbit_topology g r _ _ n.1).2.1 _ w).1
  have m := (holds_for_section a s₀ n.1.1).top_divides_y0 a.l
  obtain ⟨p1, -, p2⟩ := split_pi_fiber (B := B) a d n.1
  have e1 := (a.l.rank_exchange g r _ _ _ _ _ _ _ s u q w q').1
  have e2 := exchange_identity a n.1 w u u₁
  have g_inverse_lipschitz : _ + theta_series_lie_algebra.product_height ((l ⊓ combined_lie_algebra 𝔲 x).1 ⊓ q_nonneg g r) x.1 = _ := measure_cross_exchange_identity a d y B n.1 w u u₁
  have eventually_property_c_at_top := (measure_decomposition_with_intersection (B := B) a d y n1 s₁).2
  have bounded_height_and_index_main_implication : _ ≤ theta_series_lie_algebra.product_height (l.1 ⊓ theta_series_lie_algebra.combined_lie_algebra theta_series_sub T' ⊓ q_nonneg g r) T' := (((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ w.1).2.2.2.2.2 _ s₁).2.2.1.ge.trans
    (theta_series_lie_algebra.lie_ideal_monotone (le_inf (le_inf u₁ le_sup_right) c₁) T')
  have G : B.shifted_value x ∘ transfer_structure_congruence.probability_x e' (B.e ∘ .inl) id = transfer_structure_congruence.probability_x e' (B.π (theta_series_lie_algebra.delta_i x.1)) (B.shifted_value x) := by rw [coprod_map_comp, compose_inl_eq_pi]; rfl
  have h_main_conjunction := (h.2.1 _ _).2 ⟨p1.1, n.2.1⟩
  have G2 := (h.2.1 _ _).2 ⟨pi_in_X w.1, w'.1⟩
  have to_onnf_abbrev := fun V => measure_preservation_under_embedding (V := V) (coproduct_with_embedding_is_embedding h (left_inclusion_is_embedding B.prod_card_bound)) (right_inclusion_is_embedding h) (fun i => coprod_map_apply_inr i) n.2.1 (G ▸ h_main_conjunction)
  rw [G] at to_onnf_abbrev
  have nonzero_weight_existence_main_implication_chains_2 := neighborhood_invariant_sum y (inter_simultaneous_diagonalization_lie ((left_inclusion_is_embedding h).top_divides_y0 h_main_conjunction (by rwa [projection_recovery])) ((right_inclusion_is_embedding h).top_divides_y0 h_main_conjunction (by rw [cross_projection_vanishes]; exact n.2)))
    ⟨G2, real_span_inf.ge ⟨mem_comap_iff_comp.2 (by rw [Pi.sub_comp, projection_recovery, projection_recovery]; exact (p2 _ w).2), mem_comap_iff_comp.2 (by rw [Pi.sub_comp, cross_projection_vanishes, cross_projection_vanishes]; exact w'.2)⟩⟩
  have h_weight_2 : E'.sd (transfer_structure_congruence.probability_x e' (B.π (theta_series_lie_algebra.delta_i x.1)) (B.shifted_value x)) = B.E.sd (B.shifted_value x) := by
    simpa only [data_bundle_almost_complex_lattice_automorphic.sd, make_tuple, Submodule.comap_top, top_inf_eq] using to_onnf_abbrev ⊤
  rw [to_onnf_abbrev, h_weight_2, zero_on_trivial_support (y := transfer_structure_congruence.probability_x e' (B.π (theta_series_lie_algebra.delta_i T')) y') fun v b c => by
    obtain ⟨b, b'⟩ := real_span_inf.le b
    have bound_iterated := mem_comap_iff_comp.1 (real_span_mono.2 ((left_inclusion_is_embedding h).minimal_sub_object (by rw [projection_recovery]; exact pi_in_X w.1)) b')
    have k_leq_R_bound := mem_comap_iff_comp.1 (real_span_mono.2 ((right_inclusion_is_embedding h).minimal_sub_object (by rw [cross_projection_vanishes]; exact w'.1)) b')
    have c1 := (left_inclusion_is_embedding h).pp c
    have c2 := (right_inclusion_is_embedding h).pp c
    rw [projection_recovery] at bound_iterated c1
    rw [cross_projection_vanishes] at k_leq_R_bound c2
    exact coproduct_components_determine_zero (orbit_closure_of_bot.le (antisymm_like (trivial_submodule_point_properties (pi_in_X w.1)) (inter_simultaneous_diagonalization_lie (split_pi_fiber a d n1).1 (strong_implies_weak_condition (projection_satisfies_relation (pi_in_X w.1)))) bot_le
      (by omega) (real_span_inf.ge ⟨mem_comap_iff_comp.1 (real_span_inf.le b).1, bound_iterated⟩) c1)) (orbit_closure_of_bot.le (antisymm_like (trivial_submodule_point_properties w'.1)
      (inter_simultaneous_diagonalization_lie shift_two (strong_implies_weak_condition (projection_satisfies_relation w'.1))) bot_le (by omega) (real_span_inf.ge ⟨mem_comap_iff_comp.1 (real_span_inf.le b).2, k_leq_R_bound⟩) c2)),
    show make_tuple (transfer_structure_congruence.probability_x e' (B.e ∘ .inl) id) (make_tuple (e' ∘ .inl) (p_is_unit B l.1) ⊓ make_tuple (e' ∘ .inr) l.2) = p_lifts_to_ring l from Submodule.ext fun b => by
      show (b ∘ transfer_structure_congruence.probability_x e' (B.e ∘ .inl) id) ∘ (e' ∘ .inl) ∈ p_is_unit B l.1 ∧ (b ∘ transfer_structure_congruence.probability_x e' (B.e ∘ .inl) id) ∘ (e' ∘ .inr) ∈ l.2 ↔ _
      rw [coprod_map_comp, projection_recovery, cross_projection_vanishes]; exact and_comm] at nonzero_weight_existence_main_implication_chains_2
  have opaque_ten_hypothesis_implication_chain : B.E.product_height (p_lifts_to_ring (l ⊓ combined_lie_algebra 𝔲 x)) (B.shifted_value x) = B.E.product_height (p_lifts_to_ring l ⊓ B.E.minimal_sub_object (B.shifted_value x)) (B.shifted_value x) := by
    refine le_antisymm (lie_ideal_monotone (le_inf (l_component_monotone inf_le_left) fun _ t => t.1.2)) (dimension_monotone_in_submodule fun v b c => ?_)
    obtain ⟨b, b'⟩ := real_span_inf.le b
    have bound_iterated := mem_comap_iff_comp.1 (real_span_mono.2 ((left_inclusion_is_embedding B.prod_card_bound).minimal_sub_object (by rw [compose_inl_eq_pi]; exact p1.1)) b')
    have c1 := (left_inclusion_is_embedding B.prod_card_bound).pp c
    rw [compose_inl_eq_pi] at bound_iterated c1
    rw [← section_eq_pi a d s₀ n.1.1] at bound_iterated
    exact real_span_inf.ge ⟨real_span_inf.ge ⟨(real_span_inf.le b).1, b'⟩, mem_comap_iff_comp.2 (antisymm_like (split_pi_fiber a d (domination_meet a n.1 m)).1 (inter_simultaneous_diagonalization_lie p1 (split_pi_fiber a d m).1)
      (le_inf (monotone_coproduct_maps_and_lie_subalgebra_structure_3 inf_le_left) (monotone_coproduct_maps_and_lie_subalgebra_structure_3 inf_le_right)) (measure_inf_distributes_over_projection a d y n.1 m).ge (real_span_inf.ge ⟨mem_comap_iff_comp.1 (real_span_inf.le b).2, bound_iterated⟩) c1)⟩
  have bilinear_vanishing_main_implication : product_height (B := B.up h) (combined_lie_algebra theta_series_sub (T', y')) (T', y') = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra theta_series_sub T' ⊓ q_nonneg g r) T' + E'.sd (transfer_structure_congruence.probability_x e' (B.π (theta_series_lie_algebra.delta_i T')) y') :=
    section_decomposition_coproduct_maps_and_lie_subalgebra_structure (B := B.up h) a d s₁ ⟨w.1, w'.1⟩
  rw [bilinear_vanishing_main_implication, section_decomposition_coproduct_maps_and_lie_subalgebra_structure a d s₀ (membership_X_r_iff n.1.1 n.2.1), rank_formula_two_times_dim a (l := l ⊓ combined_lie_algebra 𝔲 x) fun A t => n.1.2.1 A t.1]
  omega
end automorphic_transfer_framework.L
