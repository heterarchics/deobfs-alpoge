import Proofs.algebraic_closure_countability
import Proofs.homogeneous_bilinear_decomposition
import Proofs.separation_minimal_condition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.prime_ideal_covering_property
open MvPolynomial Set
open matrix_quadratic_form_bounds.F hiding ring_like_structure_on_relation is_irreducible_component_irreducible_component_dimension_3 dim codimension_irreducible_component_dimension_3 is_maximal_irreducible_in irreducible_chain_indices
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open automorphic_forms.complex_factorization (separation_iff_pointwise group_action_separation_structure)
variable {A κ : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} {is_toric_image_set nullstellensatz_hyp : Set A → Prop} {V S : Set A}

abbrev algebraic_structure_data_centralizer_adjoin_approximation (is_toric_image_set : Set A → Prop) (V : Set A) : Set A → Prop := Maximal fun S => is_toric_image_set S ∧ S ⊆ V
theorem filter_monotone_in_family (h : 𝓕 ⊆ 𝓕') (c : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 V) : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕' V := c.imp fun _ a => ⟨a.1.trans h, a.2⟩
theorem image_set_monotone (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') : homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K ⊆ homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K' :=
  fun _ ⟨k, P, a, b, c⟩ => ⟨k, P, a, fun m => h (b m), c⟩
section
variable (n1 : height_bound_implications) (n : filter_structure_irreducible_component_dimension_3 X 𝓕)
include n1 n
theorem eq_construction {W W'} (a : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) (b : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W') (l : W ⊆ W') (d : matrix_quadratic_form_bounds.F.dim X 𝓕 W' ≤ matrix_quadratic_form_bounds.F.dim X 𝓕 W) : W = W' :=
  by_contra fun e => (((n1 _ _ _ n).2.2.2.2 W a).2 W' b (l.ssubset_of_ne e)).not_ge d
theorem maximal_subset_satisfies_property (s : least_witness_exists X 𝓕 is_toric_image_set) (h : algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set V S) : matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕 is_toric_image_set V S := ⟨s.1 S h.1.1, h.1.2, fun W w l u => by
  have a : sInf {m | ∃ T, is_toric_image_set T ∧ S ⊆ T ∧ matrix_quadratic_form_bounds.F.dim X 𝓕 T = m} ≤ matrix_quadratic_form_bounds.F.dim X 𝓕 S := Nat.sInf_le ⟨S, h.1.1, subset_rfl, rfl⟩
  obtain ⟨T₀, t₀, -⟩ := s.2 W w
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := Nat.sInf_mem (s := {m | ∃ T, is_toric_image_set T ∧ W ⊆ T ∧ matrix_quadratic_form_bounds.F.dim X 𝓕 T = m}) ⟨_, T₀, t₀.1, t₀.2, rfl⟩
  have : matrix_quadratic_form_bounds.F.dim X 𝓕 W < matrix_quadratic_form_bounds.F.dim X 𝓕 T := not_le.1 fun d => l.2 (h.2 ⟨eq_construction n1 n w (s.1 T t1) t2 d ▸ t1, u⟩ l.1)
  unfold matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3
  omega⟩
theorem exists_maximal_extension (s : ∀ S, is_toric_image_set S → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 S) (h : is_toric_image_set S) (l : S ⊆ V) : ∃ Q, algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set V Q ∧ S ⊆ Q := by
  have extract_witness_from_existential_bounded_field_degree_framework : BddAbove (matrix_quadratic_form_bounds.F.dim X 𝓕 '' {T | (is_toric_image_set T ∧ T ⊆ V) ∧ S ⊆ T}) :=
    ⟨matrix_quadratic_form_bounds.F.dim X 𝓕 X, forall_mem_image.2 fun T t => (n1 _ _ _ n).2.2.2.1 _ _ (separation_iff_pointwise.1 (s T t.1.1).1).1⟩
  obtain ⟨Q, ⟨a, b⟩, e⟩ := Nat.sSup_mem ⟨_, mem_image_of_mem _ (show S ∈ {T | (is_toric_image_set T ∧ T ⊆ V) ∧ S ⊆ T} from ⟨⟨h, l⟩, subset_rfl⟩)⟩ extract_witness_from_existential_bounded_field_degree_framework
  exact ⟨Q, ⟨a, fun T t u => (eq_construction n1 n (s Q a.1) (s T t.1) u ((le_csSup extract_witness_from_existential_bounded_field_degree_framework ⟨T, ⟨t, b.trans u⟩, rfl⟩).trans e.ge)).ge⟩, b⟩
theorem finite_maximal_subsets_via_cover (s : ∀ S, is_toric_image_set S → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 S) {𝒞 : Set (Set A)} (f : 𝒞.Finite) (c : ∀ Y ∈ 𝒞, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 Y ∧ Y ⊆ V)
    (h : ∀ Y ∈ 𝒞, {S | algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set Y S}.Finite) (u : ∀ S, is_toric_image_set S → S ⊆ V → S ⊆ ⋃₀ 𝒞) : {S | algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set V S}.Finite :=
  (f.biUnion h).subset fun S a =>
    let ⟨Y, y, l⟩ := ((n1 _ _ _ n).2.2.1 𝒞 f fun Y y => (c Y y).1).2 S (s S a.1.1) (u S a.1.1 a.1.2)
    mem_biUnion y ⟨⟨a.1.1, l⟩, fun _ t => a.2 ⟨t.1, t.2.trans (c Y y).2⟩⟩
theorem finite_maximal_subsets_direct (s : ∀ S, is_toric_image_set S → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 S) (v : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 V)
    (h : ∀ Y, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y → Y ⊆ V → {S | algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set Y S}.Finite) : {S | algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set V S}.Finite :=
  finite_maximal_subsets_via_cover n1 n s ((n1 _ _ _ n).2.1 V v).1 (fun _ y => ⟨y.1.1.1, y.1.2⟩) (fun Y y => h Y y.1.1 y.1.2)
    fun _ _ l => l.trans ((n1 _ _ _ n).2.1 V v).2.le
variable {G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} (c : group_action_separation_structure a Λ X 𝓕 𝓕') (s : ∀ S, is_toric_image_set S → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 S)
  (s2 : ∀ S', nullstellensatz_hyp S' ↔ ∃ S, is_toric_image_set S ∧ S' = theta_image_set a ⊤ S)
include c s s2
theorem finite_maximal_subsets_transfer (n' : filter_structure_irreducible_component_dimension_3 X 𝓕') (s1 : ∀ S, is_toric_image_set S → ∀ γ, is_toric_image_set (a γ '' S))
    (h : ∀ V, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕' V → {S | algebraic_structure_data_centralizer_adjoin_approximation nullstellensatz_hyp V S}.Finite) (V₀) (v₀ : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V₀) : {S | algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set V₀ S}.Finite := by
  by_contra option_condition
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V ∧ ¬ {S | algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set V S}.Finite} ⟨V₀, v₀, option_condition⟩ fun _ u => u.1.1
  choose! f f1 f2 using fun S' => (s2 S').1
  have i := (n1 _ _ _ n).1
  have at_5 := fun {W} (w : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) => automorphic_forms.complex_factorization.subset_of_union_orbits c.act (separation_iff_pointwise.1 w.1).1
  refine hV (finite_maximal_subsets_via_cover n1 n s (((h _ (c.sub_2 v)).biUnion fun S' u => (c.box_projection_property _ (s _ (f1 S' u.1.1)).1).1).image (V ∩ ·)) ?_ ?_ ?_)
  · rintro _ ⟨T, t, rfl⟩
    obtain ⟨S', u, γ, -, rfl⟩ := mem_iUnion₂.1 t
    exact ⟨i _ _ v.1 (s _ (s1 _ (f1 S' u.1.1) γ)).1, inter_subset_left⟩
  · rintro _ ⟨T, t, rfl⟩
    obtain ⟨S', u, γ, -, rfl⟩ := mem_iUnion₂.1 t
    have w := s1 _ (f1 S' u.1.1) γ
    refine finite_maximal_subsets_direct n1 n s (i _ _ v.1 (s _ w).1) fun Y y l => by_contra fun z => hV ?_
    have l' := (m ⟨y, z⟩ (l.trans inter_subset_left)).trans (l.trans inter_subset_right)
    have := c.strict n.wf v.1 (s _ w) l' (fun _ ⟨x, x1, c0_prime_bound⟩ => u.1.2 ((f2 S' u.1.1).ge ⟨γ, trivial, x, x1, c0_prime_bound.symm⟩))
    exact (finite_singleton _).subset fun S b => (b.1.2.trans l').antisymm (b.2 ⟨w, this⟩ (b.1.2.trans l'))
  · intro S b l x u
    obtain ⟨Q, q, l'⟩ := exists_maximal_extension n1 n' (is_toric_image_set := nullstellensatz_hyp) (fun S' t => (f2 S' t).symm ▸ c.sub_2 (s _ (f1 S' t))) ((s2 _).2 ⟨S, b, rfl⟩)
      (automorphic_forms.complex_factorization.orbit_monotone_irreducible_component_dimension_3 l)
    obtain ⟨γ, -, y, one_le_y_x, y2⟩ := (f2 Q q.1.1).le (l' (at_5 (s S b) u))
    exact ⟨_, ⟨_, mem_biUnion q ⟨γ, trivial, rfl⟩, rfl⟩, l u, y, one_le_y_x, y2.symm⟩
theorem finite_maximal_subsets_refinement (h : ∀ V, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V → {S | algebraic_structure_data_centralizer_adjoin_approximation is_toric_image_set V S}.Finite) (v : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕' V) : {S | algebraic_structure_data_centralizer_adjoin_approximation nullstellensatz_hyp V S}.Finite :=
  ((finite_maximal_subsets_direct n1 n s ((c.cl V).1 v).1 fun Y y _ => h Y y).image (theta_image_set a ⊤)).subset fun S' b => by
    obtain ⟨S, u, rfl⟩ := (s2 S').1 b.1.1
    obtain ⟨Q, q, l⟩ := exists_maximal_extension n1 n s u ((automorphic_forms.complex_factorization.subset_of_union_orbits c.act (separation_iff_pointwise.1 (s S u).1).1).trans b.1.2)
    exact ⟨Q, q, (b.2 ⟨(s2 _).2 ⟨Q, q.1.1, rfl⟩, (automorphic_forms.complex_factorization.orbit_monotone_irreducible_component_dimension_3 q.1.2).trans ((c.cl V).1 v).2.le⟩ (automorphic_forms.complex_factorization.orbit_monotone_irreducible_component_dimension_3 l)).antisymm
      (automorphic_forms.complex_factorization.orbit_monotone_irreducible_component_dimension_3 l)⟩
end

theorem property_C_monotone (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ, (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ ((k + 1 + 1 : ℕ) : ℝ)⁻¹ → d ≤ D := by
  refine ⟨⌈C⌉₊ ^ (k + 1 + 1) * (c + 1), fun d h => ?_⟩
  obtain rfl | d0 := d.eq_zero_or_pos
  · exact Nat.zero_le _
  have := pow_le_pow_left₀ d.cast_nonneg (h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))) (k + 1 + 1)
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) (by omega)] at this
  have t : d ^ (k + 1 + 1) ≤ ⌈C⌉₊ ^ (k + 1 + 1) * (c * d ^ k + 1) := by exact_mod_cast this
  have p := pow_pos d0 k
  refine le_of_mul_le_mul_right (((pow_succ' d k).ge.trans (Nat.pow_le_pow_right d0 (Nat.le_succ _))).trans (t.trans ?_)) p
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)
variable {θ : A → κ → ℂ} {p q : A} {σ : ℂ ≃+* ℂ}
theorem frac_ring_poly_relation_is_symmetric {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) : valid_params_probabilistic_independence_bounds y x :=
  let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem relation_trans_bounded_dependence_structure {x y z : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) (h' : valid_params_probabilistic_independence_bounds y z) : valid_params_probabilistic_independence_bounds x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem relation_preserves_property_bounded_degree_galois_centralizer {E d} {x y : κ → ℂ} (h : bounded_field_degree E d x) (e : valid_params_probabilistic_independence_bounds x y) : bounded_field_degree E d y := by
  obtain ⟨s, a, rfl⟩ := e
  exact h.imp fun L b => ⟨b.1, b.2.1, fun i j => (congrArg (· ∈ L) (mul_div_mul_left (x j) (x i) a)).mpr (b.2.2 i j)⟩
theorem proportional_ratios {c₀} (h : θ p c₀ ≠ 0) : valid_params_probabilistic_independence_bounds (θ p) (proportional_entries_from θ c₀ p) := ⟨_, inv_ne_zero h, funext fun _ => div_eq_inv_mul _ _⟩
theorem eval_vanishes_iff_under_equivalence {x y : κ → ℂ} (e : valid_params_probabilistic_independence_bounds x y) {P : MvPolynomial κ ℂ} {k} (h : P.IsHomogeneous k) : eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, a, rfl⟩ := e
  rw [solution_constraints.hom_preserves_smul h, mul_eq_zero, or_iff_right (pow_ne_zero _ a)]
theorem conj_symm_conj_is_id (h : filtered_module_data X θ σ p q) : filtered_module_data X θ σ.symm q p := by
  obtain ⟨a, b, s, c, e⟩ := h
  exact ⟨b, a, frac_ring_poly_relation_is_symmetric ⟨σ.symm s, (map_ne_zero _).2 c, funext fun i => by simp [e]⟩⟩
theorem eval_mapped_vanishes_iff (h : filtered_module_data X θ σ p q) {P : MvPolynomial κ ℂ} {k} (a : P.IsHomogeneous k) :
    eval (θ q) (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  rw [eval_vanishes_iff_under_equivalence h.2.2 (a.map _), ← σ.map_eq_zero_iff (x := eval (θ p) P)]
  exact Eq.congr_left (map_eval σ.toRingHom (θ p) P).symm
theorem membership_preserved_under_relation (h : filtered_module_data X θ σ p q) {x y} (h' : filtered_module_data X θ σ x y) (m : x ∈ unit_avoidance_subset X θ algebraic_closure_Q_in_C p) : y ∈ unit_avoidance_subset X θ algebraic_closure_Q_in_C q := ⟨h'.2.1, by
  rintro _ ⟨k, P, a, b, rfl⟩ z
  exact (eval_mapped_vanishes_iff (conj_symm_conj_is_id h') a).1 (m.2 _ ⟨k, _, a.map _, fun μ => by
    rw [coeff_map]
    exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (b μ)).algHom σ.symm.toRingHom.toRatAlgHom), rfl⟩
    ((eval_mapped_vanishes_iff (conj_symm_conj_is_id h) a).2 z))⟩
theorem lead_from_matrix {E : Subfield ℂ} (h : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) {t : Fin w → ℂ}
    (ht : ∀ i, t i ∈ E) : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  refine separation_iff_pointwise.2 ⟨fun _ a => (separation_iff_pointwise.1 h).1 a.1, fun x a b => ?_⟩
  by_cases v : x ∈ V
  · obtain ⟨i, e⟩ := not_forall.1 fun e => b ⟨v, e⟩
    refine ⟨_, ⟨1, MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _),
      fun m => ?_, rfl⟩, by simpa [sub_eq_zero] using e, fun y u => by simp [u.2 i]⟩
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
    refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
    all_goals first | exact E.one_mem | exact E.zero_mem
  · exact ((separation_iff_pointwise.1 h).2 x a v).imp fun f u => ⟨u.1, u.2.1, fun y z => u.2.2 y z.1⟩
end almost_complex_lattice_automorphic.prime_ideal_covering_property
