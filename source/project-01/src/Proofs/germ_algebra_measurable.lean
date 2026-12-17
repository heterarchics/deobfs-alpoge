import Proofs.transcendence_bounded_freeness_7
import Proofs.coeff_subring_ideal_gen
import Proofs.orbit_height_bound
set_option autoImplicit false

namespace transcendence_bounded_freeness.small_height_approximation
open MvPolynomial Filter reduction_valuation_roth E291425 Matrix
noncomputable section
variable {σ : ultrafilter_limit_structure_reduction_valuation_roth} {T ι : Type}

def block_map (x : σ.I → T → dual_algebraic_closure_Q) (t : T) : σ.Q := ((fun i => x i t : σ.I → dual_algebraic_closure_Q) : σ.Q)
def measurable_predicate (S : (T → σ.Q) → Prop) : Prop := ∃ c : σ.I → (T → dual_algebraic_closure_Q) → Prop, ∀ x, S (block_map x) ↔ ∀ᶠ i in σ.U, c i (x i)
def germ_algebra_subalgebra (σ : ultrafilter_limit_structure_reduction_valuation_roth) (T : Type) : Subalgebra σ.Q ((T → σ.Q) → σ.Q) where
  carrier := {f | ∃ g : σ.I → (T → dual_algebraic_closure_Q) → dual_algebraic_closure_Q, ∀ x, f (block_map x) = ((fun i => g i (x i) : σ.I → dual_algebraic_closure_Q) : σ.Q)}
  mul_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g * g', fun x => (congrArg₂ (· * ·) (a x) (b x)).trans (Germ.coe_mul _ _).symm⟩
  add_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g', fun x => (congrArg₂ (· + ·) (a x) (b x)).trans (Germ.coe_add _ _).symm⟩
  algebraMap_mem' c := ⟨fun i _ => σ.rep c i, fun _ => (σ.rep_coe_eq_ultraproduct_valuation_measure c).symm⟩
theorem evaluation_in_germ_algebra (t : T) : (fun x => x t) ∈ germ_algebra_subalgebra σ T := ⟨fun _ u => u t, fun _ => rfl⟩
variable {y : (T → σ.Q) → ι → σ.Q} {S S' : (T → σ.Q) → Prop}
theorem aeval_in_germ_algebra (h : ∀ j, (fun x => y x j) ∈ germ_algebra_subalgebra σ T) (G : MvPolynomial ι σ.Q) : (fun x => aeval (y x) G) ∈ germ_algebra_subalgebra σ T :=
  (congrArg (· ∈ germ_algebra_subalgebra σ T) (funext fun x => alg_hom_commutes_with_aeval_germ_algebra_measurable_vanishing (Pi.evalAlgHom σ.Q (fun _ => σ.Q) x) (fun j x => y x j) G)).mp
    (eval₂_mem (fun _ _ => (germ_algebra_subalgebra σ T).algebraMap_mem _) h)
theorem det_in_germ_algebra [Fintype ι] [DecidableEq ι] {A : (T → σ.Q) → Matrix ι ι σ.Q} (h : ∀ l k, (fun x => A x l k) ∈ germ_algebra_subalgebra σ T) :
    (fun x => (A x).det) ∈ germ_algebra_subalgebra σ T :=
  (congrArg (· ∈ germ_algebra_subalgebra σ T) (funext fun x => ((Pi.evalAlgHom σ.Q (fun _ => σ.Q) x).comp (germ_algebra_subalgebra σ T).val).map_det _)).mp
    (of fun l k => (⟨_, h l k⟩ : germ_algebra_subalgebra σ T)).det.2
theorem measurable_of_germ_algebra_coords [Finite ι] (h : ∀ j, (fun x => y x j) ∈ germ_algebra_subalgebra σ T) (R : σ.I → (ι → dual_algebraic_closure_Q) → Prop) :
    measurable_predicate fun x => ∀ᶠ i in σ.U, R i fun j => σ.rep (y x j) i := by
  choose g e using h
  exact ⟨fun i u => R i fun j => g j i u, fun x => eventually_congr ((eventually_all.2 fun j => σ.rep_coe_eventually_eq (e j x)).mono fun i q =>
    by rw [funext q])⟩
theorem zero_set_measurable_germ_algebra_measurable_vanishing {f : (T → σ.Q) → σ.Q} (h : f ∈ germ_algebra_subalgebra σ T) : measurable_predicate fun x => f x = 0 :=
  h.elim fun g e => ⟨fun i u => g i u = 0, fun x => (e x).congr_left.trans Germ.coe_eq⟩
theorem measurable_predicate.holds_for_neg (h : measurable_predicate S) : measurable_predicate fun x => ¬ S x := h.elim fun c e => ⟨fun i u => ¬ c i u, fun x =>
  (not_congr (e x)).trans Ultrafilter.eventually_not.symm⟩
theorem measurable_predicate.holds_for_and (h : measurable_predicate S) (h' : measurable_predicate S') : measurable_predicate fun x => S x ∧ S' x := h.elim fun c e => h'.elim fun c' e' =>
  ⟨fun i u => c i u ∧ c' i u, fun x => (and_congr (e x) (e' x)).trans eventually_and.symm⟩
theorem measurable_predicate.all [Finite ι] {S : ι → (T → σ.Q) → Prop} (h : ∀ j, measurable_predicate (S j)) : measurable_predicate fun x => ∀ j, S j x := by
  choose c e using h
  exact ⟨fun i u => ∀ j, c j i u, fun x => (forall_congr' fun j => e j x).trans eventually_all.symm⟩
theorem measurable_polyhedron_membership (D : exterior_clifford_module_structure σ) {y : (T → σ.Q) → Fin (D.M + 1) → σ.Q} (h : ∀ j, (fun x => y x j) ∈ germ_algebra_subalgebra σ T) : measurable_predicate fun x => y x ∈ D.P := by
  obtain ⟨s, e⟩ := IsNoetherian.noetherian D.I
  refine (congrArg measurable_predicate (funext fun x => propext (and_congr funext_iff.not (and_congr_left' ?_)))).mpr
    ((measurable_predicate.all fun j => zero_set_measurable_germ_algebra_measurable_vanishing (h j)).holds_for_neg.holds_for_and ((measurable_predicate.all fun g : s => zero_set_measurable_germ_algebra_measurable_vanishing (aeval_in_germ_algebra h g.1)).holds_for_and
      ((measurable_predicate.all fun j => measurable_of_germ_algebra_coords h fun _ u => ∃ q : ℚ, u j = q).holds_for_and (measurable_of_germ_algebra_coords h fun i u => ∃ (m n : ℕ) (c : dual_algebraic_closure_Q), m < n ∧
        (primrec_fst_of_tuple (D.f i))^[n] u = c • (primrec_fst_of_tuple (D.f i))^[m] u))))
  rw [← e, Submodule.span_le, Subtype.forall]
  rfl
theorem measurable_countable_intersection (sat : measurable_choice) {N : Type} [Countable N] [Nonempty N] {S : N → (T → σ.Q) → Prop} (h : ∀ n, measurable_predicate (S n))
    (f : ∀ s : Finset N, ∃ x, ∀ n ∈ s, S n x) : ∃ x, ∀ n, S n x := by
  classical
  obtain ⟨ε, u⟩ := exists_surjective_nat N
  choose c e using h
  obtain ⟨t, q⟩ := sat σ _ (fun n => c (ε n)) fun n => by
    obtain ⟨x, q⟩ := f ((Finset.Iic n).image ε)
    rw [show x = block_map fun i t => σ.rep (x t) i from funext fun t => (σ.rep_coe_eq_ultraproduct_valuation_measure _).symm] at q
    exact ((eventually_all_finset _).2 fun m l => (e _ _).1 (q _ (Finset.mem_image_of_mem ε l))).mono fun i a =>
      ⟨_, fun m l => a m (Finset.mem_Iic.2 l)⟩
  exact ⟨block_map t, u.forall.2 fun n => (e _ _).2 (q n)⟩
theorem vanishing_pair_implies_vanishing_vector [Fintype ι] {v : ι → σ.Q} (z : ∀ i, v i ≠ 0) (h : ∀ i j, σ.norm_tuple ![v i, v j] = 0) : σ.norm_tuple v = 0 := by
  classical
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty ι
  · exact (congrArg _ (Subsingleton.elim _ _)).trans (σ.constant_zero_ultraproduct_valuation_measure 0)
  have : ∀ s : Finset ι, ∃ (κ : Type) (_ : Fintype κ) (b : κ → σ.Q), σ.norm_tuple b = 0 ∧ (∃ k, v o = b k) ∧ ∀ i ∈ s, ∃ k, v i = b k := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨Unit, inferInstance, fun _ => v o, σ.constant_zero_ultraproduct_valuation_measure _, ⟨(), rfl⟩, by simp⟩
    | insert a s _ ih =>
      obtain ⟨κ, _, b, index_three, ⟨k, e⟩, q⟩ := ih
      refine ⟨κ × Fin 2, inferInstance, (v o)⁻¹ • fun p => b p.1 * ![v a, v o] p.2, ?_, ⟨(k, 1), by simp [← e, z]⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨⟨(k, 0), by simp [← e, z]⟩, fun i m => (q i m).elim fun l u => ⟨(l, 1), ?_⟩⟩⟩
      · rw [σ.conjugation_element_smul_zeta _ (inv_ne_zero (z o)), σ.product_additive (fun c => z o (e.trans (congrFun c k))) (fun c => z a (congrFun c 0)), index_three, h, add_zero]
      · simp [← u, mul_comm (v i), z]
  obtain ⟨κ, _, b, index_three, -, q⟩ := this Finset.univ
  exact le_zero_iff.1 ((σ.measure_monotonicity_subset (fun c => z o (congrFun c o)) fun i => q i (Finset.mem_univ i)).trans_eq index_three)
theorem homogeneous_independent_count_bound {E Q : Type} [Field E] [Field Q] [Algebra E Q] [Countable E] {s : Set Q} (h : s.Countable) :
    Countable (IntermediateField.adjoin E s) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le E s).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 h.le_aleph0) le_rfl))
variable (main_result_5_2 : reduction_condition_transcendence_bounded_freeness) {D : full_data_transcendence_bounded_freeness σ} {K : IntermediateField D.E σ.Q} {x : Fin (D.M + 1) → σ.Q}
theorem zero_not_in_domain_I : X 0 ∉ D.I := fun h => X_ne_zero _ (D.transfer_ideal_transfer.1 _ h (isHomogeneous_X _ _))
theorem field_data.map_ne_zero_2 (g : field_data D.I K x) : x 0 ≠ 0 := fun e => zero_not_in_domain_I (g _ ⟨X 0, map_X _ _⟩ 1 (isHomogeneous_X _ _) ((aeval_X _ _).trans e))
theorem field_data.smul (g : field_data D.I K x) {c : σ.Q} (z : c ≠ 0) : field_data D.I K (c • x) := fun G a e b q =>
  g G a e b ((mul_eq_zero.1 ((eval_homogeneous_scaling_integral_nullstellensatz b c x).symm.trans q)).resolve_left (pow_ne_zero _ z))
include main_result_5_2
theorem hermitian_norm (m : x ∈ D.P) (z : x 0 ≠ 0) : (x 0)⁻¹ • x ∈ D.P := (main_result_5_2 σ D.toexterior_clifford_module_structure).1 x m _ (inv_ne_zero z)
  (((m.2.2.1 0).and (σ.rep_inv (x 0))).mono fun _ ⟨⟨q, a⟩, b⟩ => ⟨q⁻¹, by rw [b, a, Rat.cast_inv]⟩)
theorem exists_normalized_element (sat : measurable_choice) (K : IntermediateField D.E σ.Q) [Countable K] : ∃ z ∈ D.P, field_data D.I K z ∧ z 0 = 1 := by
  have := D.prime
  have : Countable (tangent_space_structure D.M K) := Cardinal.mk_le_aleph0_iff.1
    (cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let N := {p : tangent_space_structure D.M K × ℕ // (map (algebraMap K σ.Q) p.1).IsHomogeneous p.2 ∧ map (algebraMap K σ.Q) p.1 ∉ D.I}
  have o : N := ⟨(X 0, 1), (isHomogeneous_X _ _).map _, by rw [map_X]; exact zero_not_in_domain_I⟩
  have := Nonempty.intro o
  obtain ⟨x, q⟩ := measurable_countable_intersection sat (S := fun (p : N) x => x ∈ D.P ∧ ¬ aeval x (map (algebraMap K σ.Q) p.1.1) = 0)
    (fun p => (measurable_polyhedron_membership D.toexterior_clifford_module_structure evaluation_in_germ_algebra).holds_for_and (zero_set_measurable_germ_algebra_measurable_vanishing (aeval_in_germ_algebra evaluation_in_germ_algebra _)).holds_for_neg) fun s => by
      obtain ⟨x, a, b⟩ := D.dense _ _ (IsHomogeneous.prod s _ _ fun p _ => p.2.1) fun c =>
        (Ideal.IsPrime.prod_mem_iff.1 c).elim fun p u => p.2.2 u.2
      rw [map_prod] at b
      exact ⟨x, fun p m => ⟨a, Finset.prod_ne_zero_iff.1 b p m⟩⟩
  have g : field_data D.I K x := by
    rintro _ ⟨G, rfl⟩ e a b
    exact by_contra fun c => (q ⟨(G, e), a, c⟩).2 b
  exact ⟨_, hermitian_norm main_result_5_2 (q o).1 g.map_ne_zero_2, g.smul (inv_ne_zero g.map_ne_zero_2), inv_mul_cancel₀ g.map_ne_zero_2⟩
theorem parametrized_family_existence (sat : measurable_choice) {W : Set σ.Q} (h : W.Countable) : ∃ (K : ℕ → IntermediateField D.E σ.Q) (z : ℕ → Fin (D.M + 1) → σ.Q),
    Monotone K ∧ W ⊆ K 0 ∧ ∀ n, tale_point_data D.I K 0 n (z n) ∧ z n ∈ D.P := by
  have : Countable D.E := homogeneous_independent_count_bound (Set.countable_range _)
  choose g g1 g2 eta2_over_eta3_cubed using fun s : {s : Set σ.Q // s.Countable} => @exists_normalized_element σ main_result_5_2 D sat (IntermediateField.adjoin D.E s.1) (homogeneous_independent_count_bound s.2)
  let V : ℕ → {s : Set σ.Q // s.Countable} := Nat.rec ⟨W, h⟩ fun _ s => ⟨s.1 ∪ Set.range (g s), s.2.union (Set.countable_range _)⟩
  exact ⟨fun n => IntermediateField.adjoin D.E (V n).1, fun n => g (V n), monotone_nat_of_le_succ fun n =>
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left, IntermediateField.subset_adjoin _ _, fun n =>
      ⟨⟨g2 _, (g1 _).2.1, eta2_over_eta3_cubed _, fun j => IntermediateField.subset_adjoin _ _ (.inr ⟨j, rfl⟩)⟩, g1 _⟩⟩
theorem field_range_embedding {K : ℕ → IntermediateField D.E σ.Q} {n : ℕ} (h : tale_point_data D.I K 0 n x) (m : x ∈ D.P) :
    ∃ c : σ.Q, c ≠ 0 ∧ tale_point_data D.I K 0 n (c • primrec_fst_of_tuple D.F x) ∧ c • primrec_fst_of_tuple D.F x ∈ D.P := by
  have := D.prime
  obtain ⟨-, a, b⟩ := main_result_5_2 σ D.toexterior_clifford_module_structure
  obtain ⟨t, G, b⟩ := b D.E D.rel_iff_char_equiv
  have f : ∀ K : IntermediateField D.E σ.Q, ∀ j, D.F j ∈ main_construction_polynomial_degree_height_tower _ K := fun K j => mem_coeff_subring_iff.2 fun α => K.algebraMap_mem ⟨_, D.rel_iff_char_equiv.1 j α⟩
  have g : field_data D.I (K n) (primrec_fst_of_tuple D.F x) := fun H u e v w => affine_set D.dim (two_pos.trans_le D.two) D.maps
    (fun i => ⟨(b i).1, fun j => ((b i).2 j).1⟩) (h.1 _ (bind1_gen_mem u (f _)) _ (v.aeval _ a) ((aeval_bind₁ _ _ _).trans w))
  obtain ⟨c, p⟩ := D.stab_u x m
  have c0 : c ≠ 0 := fun e => p.1 (by rw [e, zero_smul])
  have q := hermitian_norm main_result_5_2 p (g.smul c0).map_ne_zero_2
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ c0, one_mul] at q
  exact ⟨_, inv_ne_zero g.map_ne_zero_2, ⟨g.smul (inv_ne_zero g.map_ne_zero_2), q.2.1, inv_mul_cancel₀ g.map_ne_zero_2, fun j =>
    mul_mem (inv_mem (aeval_gen_mem (f _ 0) h.2.2.2)) (aeval_gen_mem (f _ j) h.2.2.2)⟩, q⟩
end
end transcendence_bounded_freeness.small_height_approximation
