import Proofs.valuation_subalgebra_property
import Proofs.derivative_valuation_submodule
import Proofs.homogeneous_ideal_transfer_3
import Proofs.derivation_killing_submodule
set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.G
open MvPolynomial hiding funext
open derivation_frame_existence ideal_saturation_main_theorems.valuation_ring_ideal_equivalence ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity ideal_saturation_main_theorems.B.approximation_hypotheses_valuation_definitions
namespace differential_subalgebra_valuation
variable {K R : Type} [Field K] [Field R] [Algebra K R] {n N : ℕ} {V : ValuationSubring R} (D : Fin n → Derivation K R R)

theorem tuple_x {y : Fin N → R} {u : Fin n → R} (h : ∀ i, adjugate_times_eval D (u i) ∈ Submodule.span V (Set.range fun k => adjugate_times_eval D (y k)))
    {γ : V.ValueGroup} (hγ : ∀ S : Fin n → Fin N, V.valuation (Matrix.of fun a b => D a (y (S b))).det ≤ γ) :
    V.valuation (Matrix.of fun a b => D a (u b)).det ≤ γ := by
  choose t ht using fun i => (Submodule.mem_span_range_iff_exists_fun V).1 (h i)
  have e : (Matrix.of fun a b => D a (u b)).det =
      ∑ S : Fin n → Fin N, (∏ b, (t b (S b) : R)) * (Matrix.of fun a b => D a (y (S b))).det := by
    have : ∀ a b, D a (u b) = ∑ k, (t b k : R) * D a (y k) := fun a b => by
      have := congrFun (ht b) a
      rw [Finset.sum_apply] at this
      exact this.symm
    simp only [Matrix.det_apply', Matrix.of_apply, this, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ,
      Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [e]
  refine V.valuation.map_sum_le fun S _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (prod_mem fun b _ => (t b (S b)).2))).trans (hγ S)

def sub_2 (o : Over K V) (M : Submodule V (Fin n → R)) : Subalgebra K R where
  carrier := {a | a ∈ V ∧ adjugate_times_eval D a ∈ M}
  mul_mem' := fun {a b} p q => ⟨mul_mem p.1 q.1, (funext fun k => (D k).leibniz a b :
    adjugate_times_eval D (a * b) = (⟨a, p.1⟩ : V) • adjugate_times_eval D b + (⟨b, q.1⟩ : V) • adjugate_times_eval D a) ▸ M.add_mem (M.smul_mem _ q.2) (M.smul_mem _ p.2)⟩
  add_mem' := fun {a b} p q => ⟨add_mem p.1 q.1, (funext fun k => map_add (D k) a b :
    adjugate_times_eval D (a + b) = adjugate_times_eval D a + adjugate_times_eval D b) ▸ M.add_mem p.2 q.2⟩
  algebraMap_mem' c := ⟨o c, (funext fun k => (D k).map_algebraMap c : adjugate_times_eval D (algebraMap K R c) = 0) ▸ M.zero_mem⟩

theorem affine_set (o : Over K V) (M : Submodule V (Fin n → R)) : valuation_bound_def (sub_2 D o M) V := fun a p => ⟨p.1, fun e =>
  have i : a⁻¹ ∈ V := (V.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])
  ⟨i, (funext fun k => (D k).leibniz_inv a : adjugate_times_eval D a⁻¹ = (-(⟨a⁻¹, i⟩ : V) ^ 2) • adjugate_times_eval D a) ▸ M.smul_mem _ p.2⟩⟩

theorem algebraic_elements_are_base {m : ℕ} {g : R} (h : ∀ O : ValuationSubring R, Over K O → derivation_approximation_framework.tale_point_data D O m g 1) : GT.analytic_extension_into_cone D m g := fun O _ o => by
  obtain ⟨u, a, b⟩ := h O o
  rw [one_mul, ← map_pow] at b
  obtain ⟨c, e⟩ := (O.valuation_le_iff _ _).1 b
  exact ⟨c, fun i => ⟨u i, a i⟩, e.symm⟩

theorem index_type_constructor (loc_additive : adapted_step_submodule_bounds) {x y : Fin N → R} (l₀ : Fin N) (x0 : x ≠ 0) (residual_vector : ∀ l, y l ≠ 0)
    (hr : ∀ i j, x i / x j = y i / y j) {g : R} (g_at_base : g ≠ 0) {a b : ℕ} (a0 : 0 < a) {z : Fin n → R} (f : derivation_approximation_framework.tangent_space_structure z D)
    (m_theorem : ∀ i j, GT.analytic_extension_into_cone D a (y i ^ b * y j / g))
    (cc : ∀ O : ValuationSubring R, Over K O → ∀ l, (∀ j, y j / y l ∈ O) → ∀ S : Fin n → Fin N,
      O.valuation (Matrix.of fun i j => D i (y (S j) / y l)).det ^ a ≤ O.valuation (y l ^ b * y l / g)) :
    ∃ (r : ℕ) (ψ : Fin r → R), transcendence_basis_derivations_condition K n x ψ ∧ equivalent_valuation_sets K x ψ := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin (N * N) → R, ∀ i j, ψ (finProdFinEquiv (i, j)) = y i ^ b * y j / g :=
    ⟨fun q => y (finProdFinEquiv.symm q).1 ^ b * y (finProdFinEquiv.symm q).2 / g, fun i j => by
      simp only [Equiv.symm_apply_apply]⟩
  have p0 : ∀ i j, ψ (finProdFinEquiv (i, j)) ≠ 0 := fun i j =>
    hψ i j ▸ div_ne_zero (mul_ne_zero (pow_ne_zero _ (residual_vector i)) (residual_vector j)) g_at_base
  have root_of_mapped_polynomial : ∀ i j l, ψ (finProdFinEquiv (i, j)) / ψ (finProdFinEquiv (l, l)) = (y i / y l) ^ b * (y j / y l) := fun i j l => by
    have := residual_vector l
    rw [hψ, hψ, div_pow]
    field_simp
  refine ⟨N * N, ψ, ⟨z, D, a, f.tb, Matrix.ext fun i j => (f.dual i j).trans Matrix.one_apply.symm, a0,
    finProdFinEquiv.surjective.forall.2 fun q => (hψ q.1 q.2).symm ▸ m_theorem q.1 q.2, fun O o => ?_⟩, fun O o => ?_⟩
  all_goals
    obtain ⟨B, e, half_rank, ⟨l, integral_operator_analytic, m⟩, lw⟩ := loc_additive N K R x O x0 o
    obtain ⟨lower_half_digit, le⟩ := lw l integral_operator_analytic
    simp only [hr] at m lower_half_digit le
  · refine ⟨finProdFinEquiv (l, l), fun u hu => ?_⟩
    have : Nonempty (Fin N) := ⟨l⟩
    obtain ⟨S, max_valuation⟩ := Finite.exists_max fun S : Fin n → Fin N => O.valuation (Matrix.of fun i j => D i (y (S j) / y l)).det
    have k := le (sub_2 D o (Submodule.span O (Set.range fun k => adjugate_times_eval D (y k / y l)))) (affine_set D o _) fun j =>
      ⟨m j, Submodule.subset_span ⟨j, rfl⟩⟩
    rw [hψ]
    exact (pow_le_pow_left' (tuple_x D (y := fun k => y k / y l) (fun i => (k (e.ge (hu i))).2) max_valuation) a).trans (cc O o l m S)
  · obtain ⟨B', e', h_dim_eval, -, lw'⟩ := loc_additive _ K R ψ O (fun z => p0 l₀ l₀ (congrFun z _)) o
    obtain ⟨mb', le'⟩ := lw' _ (p0 l l)
    rw [← e, ← e']
    refine congrArg _ (le_antisymm (le B' h_dim_eval fun j => ?_) (le' B half_rank (finProdFinEquiv.surjective.forall.2 fun q => ?_)))
    · have := mb' (finProdFinEquiv.surjective.forall.2 fun q => (root_of_mapped_polynomial q.1 q.2 l).symm ▸ mul_mem (pow_mem (m _) _) (m _))
        (finProdFinEquiv (l, j))
      rwa [root_of_mapped_polynomial, div_self (residual_vector l), one_pow, one_mul] at this
    · exact (root_of_mapped_polynomial q.1 q.2 l).symm ▸ mul_mem (pow_mem (lower_half_digit m _) _) (lower_half_digit m _)

end differential_subalgebra_valuation

theorem theorem_composition_implication : extended_hypothesis_structure → adapted_step_submodule_bounds → integral_closure_and_intersection_property → valuation_ring_ideal_equivalence.height_spectrum_approximation_condition := by
  intro o loc_additive _ N n d a b K _ _ I a0 index_three M
  have sum_is_type_fn := ((o.f_is_additive N n K I).1 d a b M).1
  refine ⟨sum_is_type_fn, M.cut, fun R _ _ x f => ?_⟩
  obtain ⟨J, _, G, h, rfl⟩ := C.finite_value_set_bound.homogeneous_ideal_generation M.cut
  have height_bound_implications : n + 1 ≤ N := ((o.f_is_additive N n K _).2 sum_is_type_fn).2.2 inferInstance
  have x0 : ∀ l, x l ≠ 0 := fun l z => by
    obtain ⟨P, -, p, q⟩ := M.integral K (RingHom.id K)
    have m := Ideal.mem_map_of_mem (map (RingHom.id K)) ((f.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans z))
    rw [map_X] at m
    exact X_ne_zero l (q (X l) ((p _).2 fun _ => ⟨0, by rwa [pow_zero, one_mul]⟩) (isHomogeneous_X K l))
  obtain ⟨l⟩ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin N → R, y = (x l)⁻¹ • x := ⟨_, rfl⟩
  have i0 := inv_ne_zero (x0 l)
  have residual_vector : ∀ i, y i ≠ 0 := fun i => hy ▸ mul_ne_zero i0 (x0 i)
  have hl : y l = 1 := hy ▸ inv_mul_cancel₀ (x0 l)
  have hr : ∀ i j, x i / x j = y i / y j := fun i j => hy ▸ (mul_div_mul_left _ _ i0).symm
  have hS : ∀ (P : exponential_map_posdef N K) (m : ℕ), P.IsHomogeneous m → (truncation_cone_approximation (gen G) P ↔ aeval y P = 0) := fun P m k => by
    refine (f.1 P m k).trans ?_
    rw [hy, aeval_def, aeval_def, derivation_killing_submodule.loc_scale _ _ _ k, mul_eq_zero_iff_left (pow_ne_zero _ i0)]
  have ht : IntermediateField.adjoin K (Set.range y) = ⊤ := top_le_iff.1 (f.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, j, rfl⟩
    exact (hr i j).symm ▸ div_mem (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩) (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩))))
  obtain ⟨e, γ, hγ⟩ := M.canonical
  have hγ' := ((o.sat N K (gen G)).2.2.2.2.2.1 n a b e γ).1 hγ
  obtain ⟨S, hb⟩ := derivation_killing_submodule.integrality_gluing (n := n) o.sat o.gen o.derivation_axioms_2 o.derive y l hl G h hS ht fun hx => by
    obtain ⟨w, c, h1, h2, -⟩ := hγ'.2 R _ y hx.1 hx.2
    exact ⟨w, h1, h2⟩
  obtain ⟨D, hD⟩ := (o.derivation_axioms_2 K R).2.1 n _ hb.1
  have p : frame_structure_ideal_saturation_main_theorems G l S y D := ⟨⟨fun z => residual_vector l (congrFun z l), hS⟩, hl, ht,
    ht ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range y), hb, hD⟩
  have on : is_pull_family (gen G) (algebraMap K R) y := ((o.gen N K J G).1 R _ y).1.2 ⟨p.build_monic_poly.1, fun j =>
    (hS _ d (h j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩⟩
  obtain ⟨g_at_base, -, cc⟩ := o.witt_vector_polynomial_construction N n a b e d K K R J (algebraMap K R) G γ l S y D h hγ' on hl
    (fun i c => (D i).map_algebraMap c) hD
  have fr := (o.bounded_degree_growth N n d K R J G l S y D h p a b e γ hγ').1 1
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  refine differential_subalgebra_valuation.index_type_constructor D loc_additive l (fun z => x0 l (congrFun z l)) residual_vector hr g_at_base (b := b) a0 p.frame (fun i j => differential_subalgebra_valuation.algebraic_elements_are_base D fun O o => ?_)
    fun O o l' m S' => ?_
  · have := fr (X i ^ b * X j) O (by simpa using ((isHomogeneous_X K i).pow b).mul (isHomogeneous_X K j)) o
    rwa [mul_one, pow_one, map_mul, map_pow, aeval_X, aeval_X] at this
  · obtain ⟨φ, w, -, -, k⟩ := zmod_matrix_is_integer_lift (V := O) (algebraMap K R) o (z := (y l')⁻¹ • y) fun j =>
      (congrArg (· ∈ O) (inv_mul_eq_div (y l') (y j))).mpr (m j)
    have := cc l' S' (residual_vector l')
    rw [← k, mul_comm (eval₂ _ y _), ← div_eq_iff g_at_base, mul_div_assoc] at this
    rw [← map_pow, ← this, map_mul, pow_succ]
    exact mul_le_of_le_one_left' (O.valuation_le_one _)

end ideal_saturation_main_theorems.G
