import Proofs.lie_morphism_data
import Proofs.lie_algebra_structure
import Proofs.sl2_triple_lie_algebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.M
open NormedSpace (exp)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open Lie (Ab weight_lattice_closure matrix_entrywise_bounded_analytic)
variable {n : ℕ} (L : structure_alt_jac n) {ι : Type} [Fintype ι] [DecidableEq ι] (R : vec_2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (S : Submodule ℂ (vec_2 n ℂ))

def bounded_integral_element_diophantine_approximation_valuation_3 : Prop := ∀ a ∈ S, ∀ b ∈ S, R (commutator_x L a b) = R a * R b - R b * R a
def structure_equiv_lift (y : vec_2 n ℝ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ X, X * X = -1 ∧ ∀ b ∈ S, X * R b - R b * X = (2 * I) • R (commutator_x L (σ ∘ (-I • unit_conjugate y)) b)
variable {L R S}
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem abelian_range_conclusion {r J E} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.root_data_structure L J E A ⊤) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (cm : matrix_entrywise_bounded_analytic E) (z : J ≠ 0) (h : bounded_integral_element_diophantine_approximation_valuation_3 L R (cons_bit ⊤))
    (d : R ≠ 0) (t : structure_equiv_lift L R (cons_bit ⊤) J) : Ab A (Set.range P.μ) := by
  have lie : ∀ x y, ⁅R x, R y⁆ = R (ad L ℂ x *ᵥ y) := fun x y => (h x (Top.U.element_in_span_top x) y (Top.U.element_in_span_top y)).symm
  obtain ⟨σ, i₀, n0⟩ : ∃ (σ : ℂ ≃+* ℂ) (i : _), R (σ ∘ P.e i) ≠ 0 := by
    by_contra! k
    exact d (LinearMap.ext (bounded_commuting_family.gen P (LinearMap.ker R) (fun x (u : R x = 0) y _ => (lie x y).symm.trans (by rw [u, zero_lie])) k))
  have nat_literal_bound : projection_pair_data A (fun i => R (σ ∘ P.e i)) fun i => R (σ ∘ P.f i) :=
    have r := (bounded_commuting_family.nat_literal_bound P cm σ).2
    ⟨fun i j => by rw [lie, lie, ← map_zsmul]; exact congrArg R (r.he i j), fun i j => by
      rw [lie, lie, ← map_zsmul]; exact congrArg R (r.hf i j), fun i j d => by rw [lie, ← R.map_zero]; exact congrArg R (r.eval_shifted i j d)⟩
  have ne : ∀ i, R (σ ∘ P.e i) ≠ 0 := fun i => (P.eval_shift_hom.1.con {i | R (σ ∘ P.e i) ≠ 0} ⟨i₀, n0⟩ fun i u j v w =>
    smul_ne_zero (Int.cast_ne_zero.2 v) u ((Int.cast_smul_eq_zsmul ℂ _ _).trans ((nat_literal_bound.he i j).symm.trans
      (by simp only [w, zero_lie])))).ge (Set.mem_univ i)
  obtain ⟨l, p_adic_prime_nonzero, v, v0, q⟩ := nat_literal_bound.wt (V := ι → ℂ) P.eval_shift_hom.1.two ne i₀ fun q =>
    n0 (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  have iterated_power_tower_bounded_height_finiteness : ∀ τ, Lie.paired_relation_structure A l (P.μ τ) := fun τ => by
    obtain ⟨x, sq, e⟩ := t (τ.symm.trans σ)
    have embed_single_coord : ∀ (y : vec_2 n ℂ) (m : ℤ), ad L ℂ (unit_conjugate J) *ᵥ τ ∘ y = (I * m) • τ ∘ y → ⁅x, R (σ ∘ y)⁆ = (m * (2 * I)) • R (σ ∘ y) :=
      fun y m u => (e _ (Top.U.element_in_span_top _)).trans (by
        rw [show σ ∘ y = τ.symm.trans σ ∘ τ ∘ y from congrArg (σ ∘ ·) (star_right_inverse τ y).symm, commutator_x, ← star_commutes_with_ad_mul_vec, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, u, smul_smul,
          star_commutes_with_smul, map_smul, smul_smul, show -I * (I * m) = m by rw [← mul_assoc, neg_mul, I_mul_I]; ring, map_intCast, mul_comm])
    have a := fun i => And.intro (embed_single_coord _ _ (P.eigenvalue_equation_for_P_e τ i)) ((embed_single_coord _ (-P.μ τ i) (by simpa using bounded_commuting_family.unit_factor_of_two P cm τ i)).trans
      (congrArg (· • _) (by push_cast; ring : _ = -(P.μ τ i * (2 * I)))))
    obtain ⟨c, w⟩ := weight_vector_with_integer_data.z (A := A) a v0 q
    have k : ∀ m, weight_lattice_closure A l m → weight_vector_with_integer_data (ι → ℂ) x c A _ _ (P.μ τ) l m := fun m o => by
      induction o with
      | z => exact w
      | s m i _ ih => exact ih.s nat_literal_bound P.eval_shift_hom.1.two ne a i
    exact fun m m' o o' => (k m o).iterate_R_ge_two (fun w => (mulVec_mulVec _ _ _).trans (by rw [sq, neg_mulVec, one_mulVec])) (k m' o')
  obtain ⟨τ, u⟩ := Top.U.nonzero_mu_component P left_kernel_of_one_minus_eps z
  exact ⟨l, ⟨p_adic_prime_nonzero, transpose_weight_condition P.eval_shift_hom.1 u (iterated_power_tower_bounded_height_finiteness τ)⟩, Set.forall_mem_range.2 iterated_power_tower_bounded_height_finiteness⟩
theorem simple_lie_algebra_represented (product_height : Lie.m_property) {𝔰 : Type} [LieRing 𝔰] [LieAlgebra ℂ 𝔰] [FiniteDimensional ℂ 𝔰] [LieAlgebra.IsSimple ℂ 𝔰]
    {H : LieSubalgebra ℂ 𝔰} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H) {𝓥} (a : Ab b.A 𝓥) : ∃ (s : Finset (Fin r → ℤ))
    (ρ : 𝔰 →ₗ[ℂ] Matrix s s ℂ), ρ ≠ 0 ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ x : H, ∀ μ ∈ 𝓥, has_base_supp b x μ →
      ∃ X, X * X = -1 ∧ ∀ y, X * ρ y - ρ y * X = (2 * I) • ρ ⁅x.1, y⁆ := by
  obtain ⟨ϖ, w, a⟩ := a
  obtain ⟨s, ρ, s1, s2, cancellation_mod_three⟩ := product_height 𝔰 H r b ϖ w
  refine ⟨s, ρ, fun z => w.1 (funext fun i => by_contra fun d => ?_), s2, fun x μ m v => ?_⟩
  · have k : ∀ m m' : s, m'.1 ≠ m.1 + Pi.single i 1 := fun m m' e => by simpa [z, e] using congrFun₂ (cancellation_mod_three i).1 m m'
    have := abs_le.1 (bounded_coordinates w.2 i)
    have o := (s1 _).2 (.s 0 i .z)
    rw [Pi.zero_apply] at d
    obtain e | e : ϖ i = 1 ∨ ϖ i = -1 := by omega
    exacts [k ⟨0, (s1 0).2 .z⟩ ⟨_, o⟩ (by simp [e]), k ⟨_, o⟩ ⟨0, (s1 0).2 .z⟩ (by simp [e, Pi.single_neg])]
  obtain ⟨k, hk⟩ := integer_valued_function_range_two (ν := fun m : s => m.1 ⬝ᵥ μ) fun p q => sub_dotProduct p.1 q.1 μ ▸ a μ m _ _ ((s1 _).1 p.2) ((s1 _).1 q.2)
  refine ⟨diagonal fun m => I * (2 * k + 1 - 2 * (m.1 ⬝ᵥ μ : ℤ)), ?_, fun y => ?_⟩
  · rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_neg]
    exact congrArg _ (funext fun m => by rcases hk m with e | e <;> rw [e] <;> push_cast <;> linear_combination I_mul_I)
  have := (local_chart_independence_structure.eval_shifted (b' := b) (f := LieHom.id) (x := x.1) (z := x) fun _ => rfl)
  simp only [LieHom.id_apply, v _] at this
  induction b.span_ef.ge (LieSubalgebra.mem_top y) using LieSubalgebra.lieSpan_induction with
  | zero => simp
  | add _ _ _ _ u v => rw [lie_add, map_add, map_add, smul_add, ← u, ← v]; noncomm_ring
  | smul _ _ _ u => rw [lie_smul, map_smul, map_smul, smul_comm, ← u, mul_smul_comm, smul_mul_assoc, smul_sub]
  | lie _ _ _ _ u v =>
    rw [leibniz_lie, map_add, s2 _ ⁅_, _⁆, s2 ⁅_, _⁆, smul_add, smul_sub, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm,
      ← smul_mul_assoc, ← u, ← v, s2]
    noncomm_ring
  | mem y u =>
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := u <;> ext m m' <;>
      simp only [this, map_smul, cancellation_mod_three, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, transpose_apply, of_apply,
        smul_eq_mul] <;> split_ifs with e <;> simp [e] <;> ring

variable {D : data_bundle_almost_complex_lattice_automorphic} {R : vec_2 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ} {U V : nat_le_mul_class D.n} {x y Y : vec_2 D.n ℝ}
theorem exp_ad_preserves_subspace (s : D.Sub V) (m : Y ∈ real_span_lie V) (u : y ∈ real_span_lie V) : exp (ad D.L ℝ Y) *ᵥ y ∈ real_span_lie V :=
  sub_add_cancel (_ *ᵥ y) y ▸ add_mem (adjoint_kernel_and_exponential_coordinate_bounds.ex_maps_to_ball (sub_implies_lie_sub s Y m) (sub_implies_lie_sub s Y m y u)) u
open scoped Matrix.Norms.Operator in
theorem conjugation_by_exp_ad_is_inner (s : D.Sub V) (m : Y ∈ real_span_lie V) (h : bounded_integral_element_diophantine_approximation_valuation_3 D.L R (cons_bit V)) : ∃ G G', G' * G = 1 ∧
    ∀ b ∈ cons_bit V, G' * R ((exp (ad D.L ℝ Y)).map ofReal *ᵥ b) * G = R b := by
  have k : ∀ G G' A, (∀ b ∈ V, G' * R (A *ᵥ rational_to_complex_matrix_embedding D.n b) * G = R (rational_to_complex_matrix_embedding D.n b)) → ∀ b ∈ cons_bit V, G' * R (A *ᵥ b) * G = R b := fun G G' A =>
    (span_le_iff (S := LinearMap.eqLocus ((LinearMap.mulLeftRight ℂ (G', G)).comp (R.comp A.mulVecLin)) R)).2
  refine ⟨exp (R (unit_conjugate Y)), exp (-R (unit_conjugate Y)), euler_ode_trivial_solution ℝ _, k _ _ _ fun b u => ?_⟩
  let Φ : sq_matrix D.n ℝ →ₗ[ℝ] Matrix ι ι ℂ := (R.restrictScalars ℝ).comp ((ofRealCLM.toLinearMap.compLeft _).comp
    ((mulVecBilin ℝ ℝ).flip (int_to_rat_coe b)))
  have e : ∀ A, Φ A = R (unit_conjugate (A *ᵥ int_to_rat_coe b)) := fun _ => rfl
  have := ode_submodule_invariance (R (unit_conjugate Y)) (φ := fun t : ℝ => Φ (exp (t • ad D.L ℝ Y))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' _ t)).congr_deriv ((e _).trans (by
      rw [e, ← mulVec_mulVec, mat_vec_mul_commutes_real_embedding, ← ad_complex_lifts_real, ← ad_smul_linear_bilinear_symplectic_bounds]
      exact h _ (maps_into m) _ (maps_into (exp_ad_preserves_subspace s (Submodule.smul_mem _ t m) (coe_mem_real_span u)))))
  rw [embedding_equals_composition_map, ← mat_vec_mul_commutes_real_embedding]
  simp only [e, one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  exact this
theorem structure_equiv_lift.move (a : D.good_sequence_properties V y) (m : x ∈ D.shifted_set V y) (h : bounded_integral_element_diophantine_approximation_valuation_3 D.L R (cons_bit V)) (t : structure_equiv_lift D.L R (cons_bit V) x) : structure_equiv_lift D.L R (cons_bit V) y := fun σ => by
  obtain ⟨Y, o, rfl⟩ := (adjoint_kernel_and_exponential_coordinate_bounds.is_isogeny_relation_lifting D V y (strong_implies_weak_condition a) x).1 m
  obtain ⟨X, sq, e⟩ := t σ
  obtain ⟨G, G', g1, g2⟩ : ∃ G G', G' * G = 1 ∧ ∀ b ∈ cons_bit V, G' * R (σ ∘ ((exp (ad D.L ℝ Y)).map ofReal *ᵥ b)) * G = R (σ ∘ b) := by
    let φ : Matrix ι ι ℂ ≃+* Matrix ι ι ℂ := σ.mapMatrix
    obtain ⟨G, G', g1, g2⟩ := conjugation_by_exp_ad_is_inner (R := ⟨⟨fun b => φ.symm (R (σ ∘ b)), fun b c => by
      rw [← map_add, ← map_add]; exact congrArg (fun z => φ.symm (R z)) (funext fun _ => map_add σ _ _)⟩, fun c b =>
      show φ.symm (R (σ ∘ (c • b))) = c • φ.symm (R (σ ∘ b)) by rw [star_commutes_with_smul, map_smul]; ext; simp [φ]⟩)
      a.2.1 o fun b u c v => show φ.symm _ = φ.symm _ * φ.symm _ - φ.symm _ * φ.symm _ by
        rw [commutator_x, star_commutes_with_ad_mul_vec, h _ (span_closed_under_sigma σ u) _ (span_closed_under_sigma σ v), map_sub, map_mul, map_mul]
    exact ⟨φ G, φ G', by rw [← map_mul, g1, map_one], fun b u => by simpa using congrArg φ (g2 b u)⟩
  have eta2_over_eta3_cubed := mul_eq_one_comm.1 g1
  refine ⟨G' * X * G, by rw [← g1]; linear_combination (norm := noncomm_ring) G' * X * eta2_over_eta3_cubed * X * G + G' * sq * G,
    property_from_galois_invariance σ fun b u => ?_⟩
  replace u : b ∈ cons_bit V := star_right_inverse σ b ▸ span_closed_under_sigma σ.symm u
  have k := e _ (span_closed_under_sigma σ (map_le_map_mulVecLin (A := (exp (ad D.L ℝ Y)).map ofReal) (fun c v => by
    rw [embedding_equals_composition_map, ← mat_vec_mul_commutes_real_embedding]; exact maps_into (exp_ad_preserves_subspace a.2.1 o (coe_mem_real_span v))) b u))
  have l : Matrix.map _ ofReal * Matrix.map _ ofReal = Matrix.map _ ofReal * Matrix.map _ ofReal := (Matrix.map_mul
    (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (exp_conjugation_formula (L := D.L) Y y)).trans (Matrix.map_mul (f := ofRealHom)))
  rw [commutator_x, ← star_commutes_with_ad_mul_vec, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ad_complex_lifts_real, mulVec_mulVec, ← l, ← mulVec_mulVec, ← mulVec_smul] at k
  rw [commutator_x, ← star_commutes_with_ad_mul_vec, ← g2 b u, ← g2 _ (bracket_span_closure a.2.1 _ (Submodule.smul_mem _ _ (maps_into a.2.2)) b u), ← smul_mul_assoc, ← mul_smul_comm,
    commutator_x, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ad_complex_lifts_real, show (2 * I) • R _ = _ from k.symm]
  generalize R _ = Z
  linear_combination (norm := noncomm_ring) G' * X * eta2_over_eta3_cubed * Z * G - G' * Z * eta2_over_eta3_cubed * X * G
theorem refinement_below_threshold (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) : ∀ U, D.stewart_theorem_identity U y → U ≤ D.minimal_sub_object y → ¬ U ≤ V → ∃ U' ≤ U, decision_tree_structure D y U' ∧ ¬ U' ≤ V :=
  fun U => by
    induction U using WellFoundedLT.induction with | _ U ih =>
    intro t l d
    obtain ⟨A, B, a1, a2, -, rfl, ackermann_bound_by_A⟩ := split le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 t l fun e => d (e.le.trans bot_le)
    by_cases c : A ≤ V
    · exact (ih B ackermann_bound_by_A a2 (ackermann_bound_by_A.le.trans l) fun e => d (sup_le c e)).imp fun _ u => ⟨u.1.trans ackermann_bound_by_A.le, u.2⟩
    · exact ⟨A, le_sup_left, a1, c⟩
theorem map_zero_witt_vector_filtration_construction {S : zeta_measure_structure} (X : Ext S) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (on : automorphic_forms_lie_algebra.local_trivialization_exists) (e : valuation_det_bounds D U y) (l : U ≤ V)
    (h : bounded_integral_element_diophantine_approximation_valuation_3 D.L R (cons_bit V)) (t : structure_equiv_lift D.L R (cons_bit V) y) : ∀ a ∈ cons_bit U, R a = 0 := by
  refine (span_le_iff (S := LinearMap.ker R)).2 (by_contra fun d => ?_)
  obtain ⟨U', u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := refinement_below_threshold le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 (V := ((LinearMap.ker R).restrictScalars ℚ).comap (rational_to_complex_matrix_embedding D.n)) U e.1 e.2.1 d
  obtain ⟨D₁, φ, s, em, f1, f2, -⟩ := X.ite_choice.2.2.1 D U' y double_submodule_via_product
  obtain rfl := Top.special_element_embedding.submodule_eq_image_of_mul_vec f1
  have o := adjoint_kernel_and_exponential_coordinate_bounds.top_contains_X (D := D₁) (mem_connectedComponentIn D₁.mem)
  rw [ad_subtractive_simultaneous_diagonalization_lie, Matrix.sub_mul, sub_eq_zero, Lie.delta_to_real_matrix, ← Top.special_element_embedding.ad_int_to_ring_transfer_special_element_embedding em.2, ← Top.special_element_embedding.algebra_map_int_to_real] at f2
  have w : is_morphism_data D₁ D ⊤ (map_int_to_rat φ) D₁.y₀ y := ⟨e.1.1.1, fun a _ => ⟨fun b _ => by
    rw [mulVec_mulVec, mulVec_mulVec, Top.special_element_embedding.ad_int_to_ring_transfer_special_element_embedding em.2], by rw [← coe_matrix_vecMul_commute, mulVec_mulVec, mulVec_mulVec, f2]⟩⟩
  have c1 : ∀ a b, map_ofReal_formula (map_int_to_rat φ) *ᵥ commutator_x D₁.L a b = commutator_x D.L (map_ofReal_formula (map_int_to_rat φ) *ᵥ a) (map_ofReal_formula (map_int_to_rat φ) *ᵥ b) := fun a b => by
    rw [show map_ofReal_formula (map_int_to_rat φ) = φ.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _, commutator_x, commutator_x, mulVec_mulVec b, mulVec_mulVec b,
      Top.special_element_embedding.ad_int_to_ring_transfer_special_element_embedding em.2]
  have c2 : ∀ a ∈ cons_bit ⊤, map_ofReal_formula (map_int_to_rat φ) *ᵥ a ∈ cons_bit V := map_le_map_mulVecLin fun a _ => rational_matrix_complexification_compat _ a ▸ set_Q_membership (l (u1 ⟨a, trivial, rfl⟩))
  have h' : bounded_integral_element_diophantine_approximation_valuation_3 D₁.L (R.comp (map_ofReal_formula (map_int_to_rat φ)).mulVecLin) (cons_bit ⊤) := fun a u b v => (congrArg R (c1 a b)).trans (h _ (c2 a u) _ (c2 b v))
  have t' : structure_equiv_lift D₁.L (R.comp (map_ofReal_formula (map_int_to_rat φ)).mulVecLin) (cons_bit ⊤) D₁.y₀ := fun σ => (t σ).imp fun X k => ⟨k.1, property_from_galois_invariance σ fun b u =>
    (k.2 _ (c2 _ u)).trans (congrArg (fun z => (2 * I) • R z) (by
      have := congrArg (·.map ofRealHom) f2
      simp only [Matrix.map_mul] at this
      rw [mulVecLin_apply, commutator_x, commutator_x, ← star_commutes_with_ad_mul_vec, ← rational_matrix_fixed_by_sigma σ, ← col_mulVec_multiplicative, ← col_mulVec_multiplicative, ← star_commutes_with_ad_mul_vec, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, smul_mulVec,
        mulVec_smul, mulVec_mulVec, mulVec_mulVec, ad_complex_lifts_real, ad_complex_lifts_real]
      exact congrArg (fun A => σ ∘ (-I • A *ᵥ b)) this))⟩
  obtain ⟨J, delta_x_expansion_sum, E, r, A, cm, P, -⟩ := X.lie.1 _ _ _ D₁.mem ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
  obtain ⟨g, m, ⟨C⟩⟩ := (X.lie.2.1 _ _ J (bounded_lattice_approximation.mem_limit_set_implies_in_domain delta_x_expansion_sum) E r A P cm).1 (or_iff_not_imp_left.2 fun z => abelian_range_conclusion P (bounded_lattice_approximation.mem_limit_set_implies_in_domain delta_x_expansion_sum) cm z h'
    (fun k => triple_product_of_t_minus_one_is_zero (Submodule.map_le_iff_le_comap.2 fun a _ => (congrArg R (rational_matrix_complexification_compat _ a).symm).trans (LinearMap.congr_fun k _)))
    (t'.move ⟨delta_x_expansion_sum, o.2.1, mem_real_span_top⟩ ⟨o.1, mem_real_span_top⟩ h'))
  obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := w.symm o fun a _ k => ((s.2 (LinearMap.ker (map_int_to_rat φ).mulVecLin) fun b c (v : _ *ᵥ c = 0) =>
    ((w.2 b trivial).1 c trivial).trans (by rw [v, mulVec_zero])).resolve_right fun z => double_submodule_via_product.1.2 (by
      rw [LinearMap.ker_eq_top.1 z, Submodule.map_zero])).le k
  exact (char_of.1 e).2.2 _ u1 double_submodule_via_product.1.2 double_submodule_via_product.1.1 (k_leq_R_bound.signed_sup_helper (U' := ⊤) (forall_image_of_forall fun a _ k => by
    rw [(bound_iterated a trivial).symm.trans k, map_zero]) (fun _ _ => trivial) (top_morphism_data_lie_rep on C ((connectedComponentIn_eq delta_x_expansion_sum).le o.1)))

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
