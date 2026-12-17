import Mathlib
import Proofs.derivation_lift_frame_structure
import Proofs.conjugate_derivation_pullback
import Proofs.homogeneous_degree_algebra
import Proofs.derivation_expansion_toroidal
import Proofs.evaluation_ideal_preservation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace
open Matrix Filter Topology
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is algebraic_closure_Q_in_C)

theorem orbit_matrix_decomposition {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {C : D.galois_descent_data_approximation_admissibility} {m : T.main_structure_graded_algebra_evaluation_complex} (h : Is o 1 C 3 m) :
    ∀ γ ∈ m.Γ, ∃ β ∈ D.tag_of 3, o.mat γ = int_vec_to_rat β := by
  intro γ hγ
  obtain ⟨β, hβ, e⟩ := (h.tag_of γ).1 hγ
  exact ⟨β, hβ, by rw [one_mul, mul_one] at e; rw [e]; rfl⟩

section
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : galois_descent_framework.matrix_inverse_data D} (μ : main_structure_frame_derivation_lift K)
def mem_and_val (y : vec_2 D.n ℝ) (a : μ.M) (z : ℂ) : Prop := a ∈ μ.O y ∧ μ.val y a = z
variable {μ} {y : vec_2 D.n ℝ} (hy : y ∈ D.X) {a a' : μ.M} {z z' : ℂ}
include hy
theorem mem_and_val.add (h : mem_and_val μ y a z) (h' : mem_and_val μ y a' z') : mem_and_val μ y (a + a') (z + z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨add_mem h.1 h'.1, (e (⟨a, h.1⟩ + ⟨a', h'.1⟩)).symm.trans (by rw [map_add, e, e, h.2, h'.2])⟩
theorem mem_and_val.mul (h : mem_and_val μ y a z) (h' : mem_and_val μ y a' z') : mem_and_val μ y (a * a') (z * z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨mul_mem h.1 h'.1, (e (⟨a, h.1⟩ * ⟨a', h'.1⟩)).symm.trans (by rw [map_mul, e, e, h.2, h'.2])⟩
theorem mem_and_val.const (z : ℂ) : mem_and_val μ y (algebraMap ℂ μ.M z) z :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨algebraMap_mem _ z, (e (algebraMap ℂ _ z)).symm.trans (ε.commutes z)⟩
theorem mem_and_val.integrable_zero_2 : mem_and_val μ y 0 0 := map_zero (algebraMap ℂ μ.M) ▸ mem_and_val.const hy 0
theorem mem_and_val.one_2 : mem_and_val μ y 1 1 := map_one (algebraMap ℂ μ.M) ▸ mem_and_val.const hy 1
theorem mem_and_val.smul (s : ℂ) (h : mem_and_val μ y a z) : mem_and_val μ y (s • a) (s * z) :=
  Algebra.smul_def s a ▸ (mem_and_val.const hy s).mul hy h
theorem mem_and_val.neg_2 (h : mem_and_val μ y a z) : mem_and_val μ y (-a) (-z) := by simpa using h.smul hy (-1)
theorem mem_and_val.spectrum_ncard (h : mem_and_val μ y a z) (hz : z ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hz (h.2.symm.trans (mem_and_val.integrable_zero_2 hy).2)
theorem mem_and_val.action_preserves_membership (h : mem_and_val μ y a z) (hz : z ≠ 0) : mem_and_val μ y a⁻¹ z⁻¹ := by
  have m : a⁻¹ ∈ μ.O y := ((μ.hom y hy).2.2.2 a h.1).1 (h.2.symm ▸ hz)
  have p := h.mul hy (⟨m, rfl⟩ : mem_and_val μ y a⁻¹ (μ.val y a⁻¹))
  rw [mul_inv_cancel₀ (h.spectrum_ncard hy hz)] at p
  refine ⟨m, ?_⟩
  have q : z * μ.val y a⁻¹ = 1 := p.2.symm.trans (mem_and_val.one_2 hy).2
  exact eq_inv_of_mul_eq_one_right q
theorem mem_and_val.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, mem_and_val μ y (a i) (z i)) (s : Finset ι) :
    mem_and_val μ y (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using mem_and_val.integrable_zero_2 hy
  | cons i s m ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i).add hy ih
theorem unique_frame_derivation_lift (h : ∀ᶠ x in 𝓝[D.X] y, ∃ z, mem_and_val μ x a z ∧ mem_and_val μ x a' z) : a = a' := by
  have e : ∀ᶠ x in 𝓝[D.X] y, mem_and_val μ x (a + -a') 0 := (h.and self_mem_nhdsWithin).mono fun x ⟨⟨z, p, q⟩, m⟩ =>
    add_neg_cancel z ▸ p.add m (q.neg_2 m)
  exact add_neg_eq_zero.1 (((μ.hom y hy).2.2.2 _ (e.self_of_nhdsWithin hy).1).2.2.2.2.1 (e.mono fun x p => p.2))
end

section
variable {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D)
def eval_at_section (F : T.R) : vec_2 D.n ℝ → ℂ := fun y => T.ev (o.sec y) F
theorem eval_at_section_mul (F G : T.R) (y : vec_2 D.n ℝ) : eval_at_section o (F * G) y = eval_at_section o F y * eval_at_section o G y := map_mul _ _ _
theorem eval_at_section_add (F G : T.R) (y : vec_2 D.n ℝ) : eval_at_section o (F + G) y = eval_at_section o F y + eval_at_section o G y := map_add _ _ _
theorem eval_at_section_one (y : vec_2 D.n ℝ) : eval_at_section o 1 y = 1 := map_one _
theorem eval_at_section_vanishing {j : ℕ} {F : T.R} (hF : T.cyclic_vector_property_cartan_subalgebra_spectral j F) : eval_at_section o F ∈ D.tempered_analytic_functions := by
  obtain ⟨A, hA, hf⟩ := T.cocycle_ray_open F
  obtain ⟨M, hM, hM'⟩ := (o.op A).1 hA
  exact ((o.theta_specialization M j (eval_at_section o F) hM).2 ⟨1, fun _ => 1, fun _ => F,
    fun _ => ⟨hF, fun a γ hγ e => hf a (hM' a γ hγ e)⟩, fun y _ => by simp [eval_at_section]⟩).1
theorem pr_maps_into_D_X_frame_derivation_lift (x : T.X) : o.pr x ∈ D.X := by rw [← o.im.1]; exact Set.mem_range_self x
theorem sec_pr_scalar_multiple (x : T.X) : ∃ s : ℂˣ, o.sec (o.pr x) = s • x :=
  (o.im.2 x (o.sec (o.pr x))).1 (o.sc _ (pr_maps_into_D_X_frame_derivation_lift o x)).1.symm
theorem eval_pr_scalar_power (x : T.X) : ∃ s : ℂˣ, ∀ {j'} {F' : T.R}, T.cyclic_vector_property_cartan_subalgebra_spectral j' F' →
    eval_at_section o F' (o.pr x) = s.1 ^ j' * T.ev x F' := by
  obtain ⟨s, e⟩ := sec_pr_scalar_multiple o x
  exact ⟨s, fun {j'} {F'} h => by rw [eval_at_section, e]; exact h s x⟩
theorem one_frame_derivation_lift : T.cyclic_vector_property_cartan_subalgebra_spectral 0 (1 : T.R) := fun s x => by simp
theorem zero_frame_derivation_lift (j : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral j (0 : T.R) := fun s x => by simp
theorem mul_frame_derivation_lift {j j' : ℕ} {F G : T.R} (hF : T.cyclic_vector_property_cartan_subalgebra_spectral j F) (hG : T.cyclic_vector_property_cartan_subalgebra_spectral j' G) : T.cyclic_vector_property_cartan_subalgebra_spectral (j + j') (F * G) := fun s x => by
  have a := hF s x
  have b := hG s x
  simp only at a b ⊢
  rw [map_mul, map_mul, a, b, pow_add]; ring
theorem add_frame_derivation_lift {j : ℕ} {F G : T.R} (hF : T.cyclic_vector_property_cartan_subalgebra_spectral j F) (hG : T.cyclic_vector_property_cartan_subalgebra_spectral j G) : T.cyclic_vector_property_cartan_subalgebra_spectral j (F + G) := fun s x => by
  have a := hF s x
  have b := hG s x
  simp only at a b ⊢
  rw [map_add, map_add, a, b]; ring
theorem nonzero_has_nonzero_eval {F : T.R} (h : F ≠ 0) : ∃ x, T.ev x F ≠ 0 := by
  by_contra hc
  push Not at hc
  have li := T.ind {F} ((linearIndepOn_singleton_iff algebraic_closure_Q_in_C).2 h)
  exact (linearIndepOn_singleton_iff ℂ).1 li (funext hc)
end

section
variable {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) {K : galois_descent_framework.matrix_inverse_data D} (μ : main_structure_frame_derivation_lift K)
def order_at_point_def (f g : T.R) (b : μ.M) : Prop := ∀ y ∈ D.X, eval_at_section o g y ≠ 0 → mem_and_val μ y b (eval_at_section o f y / eval_at_section o g y)
variable {o μ}
theorem eval_eventually_nonzero (μ : main_structure_frame_derivation_lift K) {j : ℕ} {G : T.R} (hG : T.cyclic_vector_property_cartan_subalgebra_spectral j G) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (h : eval_at_section o G y ≠ 0) :
    ∀ᶠ x in 𝓝[D.X] y, eval_at_section o G x ≠ 0 := by
  obtain ⟨c, hc⟩ := μ.coeff_is_integral _ (eval_at_section_vanishing o hG) _ (eval_at_section_vanishing o one_frame_derivation_lift)
  have ev : ∀ x ∈ D.X, mem_and_val μ x c (eval_at_section o G x) := fun x hx => by
    have := hc x hx (by rw [eval_at_section_one]; exact one_ne_zero)
    exact ⟨this.1, by simpa [eval_at_section_one] using this.2⟩
  have m := (ev y hy).action_preserves_membership hy h
  filter_upwards [((μ.hom y hy).2.2.2 _ m.1).2.2.1, self_mem_nhdsWithin] with x hx hX
  intro z
  have p := (ev x hX).mul hX (⟨hx, rfl⟩ : mem_and_val μ x c⁻¹ (μ.val x c⁻¹))
  rw [z, zero_mul, mul_inv_cancel₀ ((ev y hy).spectrum_ncard hy h)] at p
  exact one_ne_zero (p.2.symm.trans (mem_and_val.one_2 hX).2).symm
theorem nonzero_filtration_elem_has_nonzero_eval {j : ℕ} {G : T.R} (hG : T.cyclic_vector_property_cartan_subalgebra_spectral j G) (h : G ≠ 0) : ∃ y ∈ D.X, eval_at_section o G y ≠ 0 := by
  obtain ⟨x, hx⟩ := nonzero_has_nonzero_eval h
  obtain ⟨s, hs⟩ := eval_pr_scalar_power o x
  exact ⟨o.pr x, pr_maps_into_D_X_frame_derivation_lift o x, by rw [hs hG]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx⟩
theorem order_well_defined_frame_derivation_lift {j j' : ℕ} {f g f' g' : T.R} (hg : T.cyclic_vector_property_cartan_subalgebra_spectral j g) (hg' : T.cyclic_vector_property_cartan_subalgebra_spectral j' g') (g_at_base : g * g' ≠ 0)
    (e : f * g' = f' * g) {b b' : μ.M} (hb : order_at_point_def o μ f g b) (hb' : order_at_point_def o μ f' g' b') : b = b' := by
  obtain ⟨y, hy, kernel_nonzero⟩ := nonzero_filtration_elem_has_nonzero_eval (mul_frame_derivation_lift hg hg') g_at_base
  refine unique_frame_derivation_lift hy ?_
  filter_upwards [eval_eventually_nonzero μ (mul_frame_derivation_lift hg hg') hy kernel_nonzero, self_mem_nhdsWithin] with x hx hX
  rw [eval_at_section_mul] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := right_ne_zero_of_mul hx
  refine ⟨_, hb x hX h1, ?_⟩
  have := hb' x hX h2
  have v : eval_at_section o f' x / eval_at_section o g' x = eval_at_section o f x / eval_at_section o g x := by
    rw [div_eq_div_iff h2 h1, ← eval_at_section_mul, ← eval_at_section_mul, e]
  rwa [v] at this
theorem order_exists {j j' : ℕ} {f g : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral j' g) : ∃ b, order_at_point_def o μ f g b := by
  obtain ⟨b, hb⟩ := μ.coeff_is_integral _ (eval_at_section_vanishing o hf) _ (eval_at_section_vanishing o hg)
  exact ⟨b, fun y hy h => ⟨(hb y hy h).1, eq_div_of_mul_eq h (hb y hy h).2⟩⟩
end

section
variable {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) {K : galois_descent_framework.matrix_inverse_data D} (μ : main_structure_frame_derivation_lift K)
def represents_def (a : T.F) (j : ℕ) (f g : T.R) : Prop := T.cyclic_vector_property_cartan_subalgebra_spectral j f ∧ T.cyclic_vector_property_cartan_subalgebra_spectral j g ∧ g ≠ 0 ∧ T.φ a = T.ι f / T.ι g
theorem nonzero_implies_nonzero {g : T.R} (h : g ≠ 0) : T.ι g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h
theorem every_element_representable (a : T.F) : ∃ j f g, represents_def a j f g := by
  obtain ⟨j, f, g, hf, hg, e⟩ := (T.range_characterization_of_embedding _).1 (RingHom.mem_range_self _ a)
  by_cases g_at_base : g = 0
  · refine ⟨0, 0, 1, zero_frame_derivation_lift 0, one_frame_derivation_lift, one_ne_zero, ?_⟩
    rw [e, g_at_base]; simp
  · exact ⟨j, f, g, hf, hg, g_at_base, e⟩
theorem representation_cross_product {a : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : represents_def a j f g) (r' : represents_def a j' f' g') :
    f * g' = f' * g := by
  have := r.2.2.2.symm.trans r'.2.2.2
  rw [div_eq_div_iff (nonzero_implies_nonzero r.2.2.1) (nonzero_implies_nonzero r'.2.2.1), ← map_mul, ← map_mul] at this
  exact IsFractionRing.injective T.R T.Ω this
theorem one_represented_by_one_one : represents_def (1 : T.F) 0 1 1 := ⟨one_frame_derivation_lift, one_frame_derivation_lift, one_ne_zero, by simp⟩
theorem zero_represented_by_zero_one : represents_def (0 : T.F) 0 0 1 := ⟨zero_frame_derivation_lift 0, one_frame_derivation_lift, one_ne_zero, by simp⟩
theorem rel_mul_mul {a a' : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : represents_def a j f g) (r' : represents_def a' j' f' g') :
    represents_def (a * a') (j + j') (f * f') (g * g') :=
  ⟨mul_frame_derivation_lift r.1 r'.1, mul_frame_derivation_lift r.2.1 r'.2.1, mul_ne_zero r.2.2.1 r'.2.2.1, by
    rw [map_mul, r.2.2.2, r'.2.2.2, map_mul, map_mul, div_mul_div_comm]⟩
theorem rel_add_mul {a a' : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : represents_def a j f g) (r' : represents_def a' j' f' g') :
    represents_def (a + a') (j + j') (f * g' + f' * g) (g * g') :=
  ⟨add_frame_derivation_lift (mul_frame_derivation_lift r.1 r'.2.1) (add_comm j' j ▸ mul_frame_derivation_lift r'.1 r.2.1), mul_frame_derivation_lift r.2.1 r'.2.1,
    mul_ne_zero r.2.2.1 r'.2.2.1, by
    rw [map_add, r.2.2.2, r'.2.2.2, div_add_div _ _ (nonzero_implies_nonzero r.2.2.1) (nonzero_implies_nonzero r'.2.2.1), map_add, map_mul, map_mul,
      map_mul]; ring⟩
variable {o μ}
theorem val_mul_mul {f g f' g' : T.R} {b b' : μ.M} (hb : order_at_point_def o μ f g b) (hb' : order_at_point_def o μ f' g' b') :
    order_at_point_def o μ (f * f') (g * g') (b * b') := fun y hy h => by
  rw [eval_at_section_mul] at h
  have := (hb y hy (left_ne_zero_of_mul h)).mul hy (hb' y hy (right_ne_zero_of_mul h))
  rwa [div_mul_div_comm, ← eval_at_section_mul, ← eval_at_section_mul] at this
theorem val_add_mul {f g f' g' : T.R} {b b' : μ.M} (hb : order_at_point_def o μ f g b) (hb' : order_at_point_def o μ f' g' b') :
    order_at_point_def o μ (f * g' + f' * g) (g * g') (b + b') := fun y hy h => by
  rw [eval_at_section_mul] at h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  have := (hb y hy h1).add hy (hb' y hy h2)
  rw [div_add_div _ _ h1 h2] at this
  rw [eval_at_section_add, eval_at_section_mul, eval_at_section_mul, eval_at_section_mul]
  convert this using 2 <;> ring
theorem val_one_frame_derivation_lift_3 : order_at_point_def o μ 1 1 1 := fun y hy _ => by rw [eval_at_section_one, div_one]; exact mem_and_val.one_2 hy
theorem val_zero_frame_derivation_lift_3 : order_at_point_def o μ 0 1 0 := fun y hy _ => by
  rw [eval_at_section_one, div_one, show eval_at_section o 0 y = 0 from map_zero _]; exact mem_and_val.integrable_zero_2 hy
variable (o μ)
theorem val_exists (a : T.F) : ∃ b : μ.M, ∀ j f g, represents_def a j f g → order_at_point_def o μ f g b := by
  obtain ⟨j, f, g, r⟩ := every_element_representable a
  obtain ⟨b, hb⟩ := order_exists (o := o) (μ := μ) r.1 r.2.1
  refine ⟨b, fun j' f' g' r' => ?_⟩
  obtain ⟨b', hb'⟩ := order_exists (o := o) (μ := μ) r'.1 r'.2.1
  rwa [order_well_defined_frame_derivation_lift r.2.1 r'.2.1 (mul_ne_zero r.2.2.1 r'.2.2.1) (representation_cross_product r r') hb hb']
def valuation_map_frame_derivation_lift (a : T.F) : μ.M := (val_exists o μ a).choose
theorem valuation_map_spec (a : T.F) {j : ℕ} {f g : T.R} (r : represents_def a j f g) : order_at_point_def o μ f g (valuation_map_frame_derivation_lift o μ a) :=
  (val_exists o μ a).choose_spec j f g r
def ring_hom : T.F →+* μ.M where
  toFun := valuation_map_frame_derivation_lift o μ
  map_one' := order_well_defined_frame_derivation_lift one_frame_derivation_lift one_frame_derivation_lift (by simp) rfl (valuation_map_spec o μ 1 one_represented_by_one_one) val_one_frame_derivation_lift_3
  map_zero' := order_well_defined_frame_derivation_lift one_frame_derivation_lift one_frame_derivation_lift (by simp) rfl (valuation_map_spec o μ 0 zero_represented_by_zero_one) val_zero_frame_derivation_lift_3
  map_mul' a a' := by
    obtain ⟨j, f, g, r⟩ := every_element_representable a
    obtain ⟨j', f', g', r'⟩ := every_element_representable a'
    have r2 := rel_mul_mul r r'
    exact order_well_defined_frame_derivation_lift r2.2.1 r2.2.1 (mul_ne_zero r2.2.2.1 r2.2.2.1) rfl (valuation_map_spec o μ _ r2)
      (val_mul_mul (valuation_map_spec o μ a r) (valuation_map_spec o μ a' r'))
  map_add' a a' := by
    obtain ⟨j, f, g, r⟩ := every_element_representable a
    obtain ⟨j', f', g', r'⟩ := every_element_representable a'
    have r2 := rel_add_mul r r'
    exact order_well_defined_frame_derivation_lift r2.2.1 r2.2.1 (mul_ne_zero r2.2.2.1 r2.2.2.1) rfl (valuation_map_spec o μ _ r2)
      (val_add_mul (valuation_map_spec o μ a r) (valuation_map_spec o μ a' r'))
theorem ring_hom_spec (a : T.F) {j : ℕ} {f g : T.R} (r : represents_def a j f g) : order_at_point_def o μ f g (ring_hom o μ a) :=
  valuation_map_spec o μ a r
theorem val_extension {x : T.X} {a : T.F} {z : ℂ} (h : Val ⊥ x a z) : mem_and_val μ (o.pr x) (ring_hom o μ a) z := by
  obtain ⟨j, f, -, g, -, hf, hg, hx, e1, e2⟩ := h
  have g_at_base : g ≠ 0 := fun h => hx (by rw [h, map_zero])
  have r : represents_def a j f g := ⟨hf, hg, g_at_base, eq_div_of_mul_eq (nonzero_implies_nonzero g_at_base) e1⟩
  obtain ⟨s, hs⟩ := eval_pr_scalar_power o x
  have hgy : eval_at_section o g (o.pr x) ≠ 0 := by rw [hs hg]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx
  have := ring_hom_spec o μ a r _ (pr_maps_into_D_X_frame_derivation_lift o x) hgy
  rw [hs hf, hs hg, mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero)] at this
  rwa [← eq_div_of_mul_eq hx e2] at this
end

section
variable {T : structure_equiv_lift}
theorem nonzero_prod_finset {ι : Type} (s : Finset ι) {j : ι → ℕ} {g : ι → T.R} (h : ∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral (j i) (g i)) :
    T.cyclic_vector_property_cartan_subalgebra_spectral (∑ i ∈ s, j i) (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using one_frame_derivation_lift
  | cons i s m ih => rw [Finset.sum_cons, Finset.prod_cons]; exact mul_frame_derivation_lift (h i) ih
theorem lin_indep_eval {ι : Type} [Fintype ι] (z : ι → ℂ) (li : LinearIndependent algebraic_closure_Q_in_C z) (F : ι → T.R)
    (h : ∀ x, ∑ i, z i * T.ev x (F i) = 0) : ∀ i, F i = 0 := by
  classical
  set V := Submodule.span algebraic_closure_Q_in_C (Set.range F)
  haveI : FiniteDimensional algebraic_closure_Q_in_C V := FiniteDimensional.span_of_finite algebraic_closure_Q_in_C (Set.finite_range F)
  let b := Module.finBasis algebraic_closure_Q_in_C V
  let e : Fin (Module.finrank algebraic_closure_Q_in_C V) → T.R := fun k => (b k : T.R)
  have h_injective_12 : Function.Injective e := Subtype.val_injective.comp b.injective
  have h_witt_coefficient_2 : LinearIndependent algebraic_closure_Q_in_C e := b.linearIndependent.map' V.subtype V.ker_subtype
  have h_lin_indep_10 : LinearIndependent ℂ ((fun (f : T.R) (x : T.X) => T.ev x f) ∘ e) :=
    (linearIndepOn_range_iff h_injective_12 (fun (f : T.R) (x : T.X) => T.ev x f)).1
      (T.ind (Set.range e) ((linearIndepOn_id_range_iff h_injective_12).2 h_witt_coefficient_2))
  have mF : ∀ i, F i ∈ V := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hc : ∀ i, F i = ∑ k, (b.repr ⟨F i, mF i⟩ k) • e k := fun i => by
    have := congrArg Subtype.val (b.sum_repr ⟨F i, mF i⟩)
    rw [Submodule.coe_sum] at this
    simpa [e] using this.symm
  have key : ∀ k, ∑ i, b.repr ⟨F i, mF i⟩ k • z i = 0 := by
    refine Fintype.linearIndependent_iff.1 h_lin_indep_10 (fun k => ∑ i, b.repr ⟨F i, mF i⟩ k • z i) (funext fun x => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply]
    rw [← h x]
    conv_rhs => enter [2, i]; rw [hc i, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_mul_assoc, mul_smul_comm]
  intro i
  rw [hc i]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Fintype.linearIndependent_iff.1 li _ (key k) i, zero_smul]
end

section
variable {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) {K : galois_descent_framework.matrix_inverse_data D} (μ : main_structure_frame_derivation_lift K)
theorem lin_indep_ring_hom (ι : Type) [Fintype ι] (z : ι → ℂ) (a : ι → T.F) (li : LinearIndependent algebraic_closure_Q_in_C z)
    (h0 : ∑ i, z i • ring_hom o μ (a i) = 0) : a = 0 := by
  classical
  choose j f g r using fun i => every_element_representable (a i)
  set G := ∏ i, g i with h_zero_2
  set F := fun i => f i * ∏ k ∈ Finset.univ.erase i, g k with h_theta_zero_linear
  have P0 : ∀ i, ∏ k ∈ Finset.univ.erase i, g k ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun k _ => (r k).2.2.1
  have hG : T.cyclic_vector_property_cartan_subalgebra_spectral (∑ k, j k) G := nonzero_prod_finset _ fun k => (r k).2.1
  have germ_at_zero : G ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (r k).2.2.1
  have linear_combination_ofR : ∀ i, represents_def (a i) (∑ k, j k) (F i) G := fun i =>
    ⟨(Finset.add_sum_erase _ j (Finset.mem_univ i)) ▸ mul_frame_derivation_lift (r i).1 (nonzero_prod_finset _ fun k => (r k).2.1), hG, germ_at_zero, by
      rw [h_zero_2, ← Finset.mul_prod_erase _ g (Finset.mem_univ i), map_mul, map_mul,
        mul_div_mul_right _ _ (nonzero_implies_nonzero (P0 i)), (r i).2.2.2]⟩
  choose e he using fun i => order_exists (o := o) (μ := μ) (linear_combination_ofR i).1 one_frame_derivation_lift
  have hE : ∀ y ∈ D.X, mem_and_val μ y (∑ i, z i • e i) (∑ i, z i * eval_at_section o (F i) y) := fun y hy => by
    have := mem_and_val.height_sum_le_bounded_arithmetic_instances_3 hy (fun i => (he i y hy (by rw [eval_at_section_one]; exact one_ne_zero)).smul hy (z i)) Finset.univ
    simpa [eval_at_section_one] using this
  obtain ⟨y0_in_domain_X, hy0, kernel_nonzero⟩ := nonzero_filtration_elem_has_nonzero_eval hG germ_at_zero
  have mu_prime_at_base : ∑ i, z i • e i = 0 := by
    refine ((μ.hom y0_in_domain_X hy0).2.2.2 _ (hE y0_in_domain_X hy0).1).2.2.2.2.1 ?_
    filter_upwards [eval_eventually_nonzero μ hG hy0 kernel_nonzero, self_mem_nhdsWithin] with y hy hY
    show μ.val y _ = 0
    rw [(hE y hY).2]
    have q := mem_and_val.height_sum_le_bounded_arithmetic_instances_3 hY (fun i => (ring_hom_spec o μ (a i) (linear_combination_ofR i) y hY hy).smul hY (z i)) Finset.univ
    rw [h0] at q
    have q0 : ∑ i, z i * (eval_at_section o (F i) y / eval_at_section o G y) = 0 := q.2.symm.trans (mem_and_val.integrable_zero_2 hY).2
    have : ∑ i, z i * eval_at_section o (F i) y = eval_at_section o G y * ∑ i, z i * (eval_at_section o (F i) y / eval_at_section o G y) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [this, q0, mul_zero]
  have cubic_diophantine_bound_for_helper_fn : ∀ x : T.X, ∑ i, z i * T.ev x (F i) = 0 := fun x => by
    obtain ⟨s, hs⟩ := eval_pr_scalar_power o x
    have hX := pr_maps_into_D_X_frame_derivation_lift o x
    have v := (mem_and_val.integrable_zero_2 hX).2.symm.trans ((mu_prime_at_base ▸ hE _ hX).2)
    have e1 : ∑ i, z i * eval_at_section o (F i) (o.pr x) = s.1 ^ (∑ k, j k) * ∑ i, z i * T.ev x (F i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs (linear_combination_ofR i).1]; ring
    rw [e1] at v
    exact (mul_eq_zero.1 v.symm).resolve_left (pow_ne_zero _ s.ne_zero)
  have ackermann_13 := lin_indep_eval z li F cubic_diophantine_bound_for_helper_fn
  funext i
  have f_i_nonzero : f i = 0 := (mul_eq_zero.1 (ackermann_13 i)).resolve_right (P0 i)
  have := (r i).2.2.2
  rw [f_i_nonzero, map_zero, zero_div] at this
  exact T.φ.injective (this.trans (map_zero _).symm)
end

section
variable {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) {K : galois_descent_framework.matrix_inverse_data D} (μ : main_structure_frame_derivation_lift K)
theorem mat_det_nonzero (g : T.G) : D.matroid_isomorphism D (o.mat g) := by
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat g)).1 (Set.mem_range_self g)
  obtain ⟨-, hom, β, -, e1, -, -⟩ := hd
  have u : IsUnit (o.mat g) := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse e1)
  exact ⟨by simpa using Matrix.rank_of_isUnit _ u, rfl, hom⟩
theorem equivariant_preservation_under_group_action (g : T.G) {π' : μ.M ≃ₐ[ℂ] μ.M} (hp : μ.coprime_polynomial_existence (o.mat g) π') {j : ℕ} {f G : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f)
    (hG : T.cyclic_vector_property_cartan_subalgebra_spectral j G) {b : μ.M} (hb : order_at_point_def o μ f G b) : order_at_point_def o μ (T.ρ g⁻¹ f) (T.ρ g⁻¹ G) (π' b) := by
  intro y hy h
  have hy' : map_to_real_x (o.mat g) *ᵥ y ∈ D.X := (P.submonoid_element_is_nonsingular (mat_det_nonzero o g)).2 y hy
  obtain ⟨s, hs, -⟩ := (o.sc y hy).2 g
  have key : ∀ {j'} {F : T.R}, T.cyclic_vector_property_cartan_subalgebra_spectral j' F → eval_at_section o (T.ρ g⁻¹ F) y * s.1 ^ j' = eval_at_section o F (map_to_real_x (o.mat g) *ᵥ y) := by
    intro j' F hF
    have e1 : eval_at_section o (T.ρ g⁻¹ F) y = T.ev (g • o.sec y) F := by
      rw [eval_at_section]; have := T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g⁻¹ F (g • o.sec y); rwa [inv_smul_smul] at this
    have e2 := hF s (g • o.sec y)
    simp only at e2
    rw [e1, eval_at_section]
    change _ = T.ev (o.sec (matrix_degree_bounded.transpose_2 (o.mat g) y)) F
    rw [hs, e2]; ring
  have hG' : eval_at_section o G (map_to_real_x (o.mat g) *ᵥ y) ≠ 0 := by
    rw [← key hG]; exact mul_ne_zero h (pow_ne_zero _ s.ne_zero)
  have ev := hb _ hy' hG'
  have m : π' b ∈ μ.O y := ((hp b).2 y hy).1.2 ev.1
  refine ⟨m, ?_⟩
  rw [((hp _).2 y hy).2 m, ev.2, ← key hf, ← key hG, mul_div_mul_right _ _ (pow_ne_zero _ s.ne_zero)]
theorem ring_hom_compatible_with_automorphism (g : T.G) (π : T.F →+* T.F) (hπ : rho_structure g π) :
    ∃ π', μ.coprime_polynomial_existence (o.mat g) π' ∧ ∀ a, ring_hom o μ (π a) = π' (ring_hom o μ a) := by
  obtain ⟨π', hp⟩ := μ.pull _ (P.submonoid_element_is_nonsingular (mat_det_nonzero o g))
  have pull : μ.coprime_polynomial_existence (o.mat g) π' := fun a => ⟨fun x => by rw [(hp a).1, P.map_ofReal_eq_coe], (hp a).2⟩
  refine ⟨π', pull, fun a => ?_⟩
  obtain ⟨j, f, G, r⟩ := every_element_representable a
  have can := o.can.1 g⁻¹
  have r' : represents_def (π a) j (T.ρ g⁻¹ f) (T.ρ g⁻¹ G) := ⟨can.2.1 j f r.1, can.2.1 j G r.2.1,
    (map_ne_zero_iff _ (AlgEquiv.injective _)).2 r.2.2.1, by
      rw [hπ a, r.2.2.2, map_div₀]; simp only [structure_equiv_lift.ext, IsFractionRing.ringEquivOfRingEquiv_algebraMap]; rfl⟩
  refine order_well_defined_frame_derivation_lift r'.2.1 r'.2.1 (mul_ne_zero r'.2.2.1 r'.2.2.1) rfl (ring_hom_spec o μ _ r') ?_
  intro y hy h
  have hy' : map_to_real_x (o.mat g) *ᵥ y ∈ D.X := (P.submonoid_element_is_nonsingular (mat_det_nonzero o g)).2 y hy
  obtain ⟨s, hs, -⟩ := (o.sc y hy).2 g
  have key : ∀ {j'} {F : T.R}, T.cyclic_vector_property_cartan_subalgebra_spectral j' F → eval_at_section o (T.ρ g⁻¹ F) y * s.1 ^ j' = eval_at_section o F (map_to_real_x (o.mat g) *ᵥ y) := by
    intro j' F hF
    have e1 : eval_at_section o (T.ρ g⁻¹ F) y = T.ev (g • o.sec y) F := by
      rw [eval_at_section]; have := T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g⁻¹ F (g • o.sec y); rwa [inv_smul_smul] at this
    have e2 := hF s (g • o.sec y)
    simp only at e2
    rw [e1, eval_at_section]
    change _ = T.ev (o.sec (matrix_degree_bounded.transpose_2 (o.mat g) y)) F
    rw [hs, e2]; ring
  have hG' : eval_at_section o G (map_to_real_x (o.mat g) *ᵥ y) ≠ 0 := by
    rw [← key r.2.1]; exact mul_ne_zero h (pow_ne_zero _ s.ne_zero)
  have ev := ring_hom_spec o μ a r _ hy' hG'
  have m : π' (ring_hom o μ a) ∈ μ.O y := ((hp _).2 y hy).1.2 ev.1
  refine ⟨m, ?_⟩
  rw [((hp _).2 y hy).2 m, ev.2, ← key r.1, ← key r.2.1, mul_div_mul_right _ _ (pow_ne_zero _ s.ne_zero)]
end

section
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem action_composition_law_frame_derivation_lift (γ δ : gl_int D.n) (J : vec_2 D.n ℝ) : multiplicative_action_instance (γ * δ) J = multiplicative_action_instance γ (multiplicative_action_instance δ J) := by
  have : (γ.1 * δ.1).map (Int.cast : ℤ → ℝ) = γ.1.map (Int.cast : ℤ → ℝ) * δ.1.map (Int.cast : ℤ → ℝ) :=
    Matrix.map_mul (L := γ.1) (M := δ.1) (f := Int.castRingHom ℝ)
  simp only [multiplicative_action_instance, Units.val_mul, this, mulVec_mulVec]
theorem action_identity_law_frame_derivation_lift (J : vec_2 D.n ℝ) : multiplicative_action_instance (1 : gl_int D.n) J = J := by
  simp [multiplicative_action_instance]
def stabilizer_subgroup_frame_derivation_lift (D : data_bundle_almost_complex_lattice_automorphic) : Subgroup (gl_int D.n) where
  carrier := {γ | preserves_structure D.L D.y₀ γ}
  one_mem' := ⟨fun x => by simp, by ext J; simp [action_identity_law_frame_derivation_lift]⟩
  mul_mem' := by
    intro γ δ hγ hδ
    refine ⟨fun x => ?_, ?_⟩
    · rw [Units.val_mul, mul_assoc, hδ.1 x, ← mul_assoc, hγ.1, mul_assoc, mulVec_mulVec]
    · have : multiplicative_action_instance (γ * δ) = multiplicative_action_instance γ ∘ multiplicative_action_instance δ := funext fun J => action_composition_law_frame_derivation_lift γ δ J
      rw [this, Set.image_comp, hδ.2, hγ.2]
  inv_mem' := by
    intro γ hγ
    have e1 : ∀ J, multiplicative_action_instance γ⁻¹ (multiplicative_action_instance γ J) = J := fun J => by rw [← action_composition_law_frame_derivation_lift, inv_mul_cancel, action_identity_law_frame_derivation_lift]
    refine ⟨fun x => ?_, ?_⟩
    · have h := hγ.1 (γ⁻¹.1 *ᵥ x)
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at h
      calc γ⁻¹.1 * ad D.L ℤ x = γ⁻¹.1 * (ad D.L ℤ x * γ.1) * γ⁻¹.1 := by
            rw [mul_assoc _ _ γ⁻¹.1, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = ad D.L ℤ (γ⁻¹.1 *ᵥ x) * γ⁻¹.1 := by
            rw [← h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · conv_lhs => rw [← hγ.2]
      rw [← Set.image_comp]
      exact (congrArg (· '' affine_set D.L D.y₀) (funext e1)).trans (Set.image_id _)
theorem cyclic_subgroup_le_stabilizer {M : ℕ} : D.tag_of M ≤ stabilizer_subgroup_frame_derivation_lift D := Subgroup.closure_le _ |>.2 fun _ h => h.1
theorem ad_map_int_cast (v : vec_2 D.n ℤ) : (ad D.L ℤ v).map (Int.cast : ℤ → ℚ) = ad D.L ℚ (fun i => (v i : ℚ)) := by
  ext i j
  simp only [ad, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]
theorem matrix_mul_map_int_cast (A B : sq_matrix D.n ℤ) : (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)
theorem stabilizer_element_gives_hom {γ : gl_int D.n} (h : preserves_structure D.L D.y₀ γ) : D.Hom D (matrix_degree_bounded.map_int_to_rat γ.1) := by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · have hi : ∀ i, matrix_degree_bounded.map_int_to_rat γ.1 * (D.L.c i).map (Int.cast : ℤ → ℚ) =
        ad D.L ℚ (matrix_degree_bounded.map_int_to_rat γ.1 *ᵥ Pi.single i 1) * matrix_degree_bounded.map_int_to_rat γ.1 := fun i => by
      have := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) (h.1 (Pi.single i 1))
      simp only [matrix_mul_map_int_cast, ad_map_int_cast] at this
      have e1 : (fun k => ((Pi.single i (1 : ℤ) : vec_2 D.n ℤ) k : ℚ)) = Pi.single i 1 := by
        ext k; simp [Pi.single_apply]
      have e2 : (fun k => ((γ.1 *ᵥ Pi.single i 1) k : ℚ)) = matrix_degree_bounded.map_int_to_rat γ.1 *ᵥ Pi.single i 1 := by
        ext k; simp [matrix_degree_bounded.map_int_to_rat, mulVec, dotProduct, Pi.single_apply]
      have g_inverse_lipschitz : ad D.L ℚ (Pi.single i 1) = (D.L.c i).map Int.cast := by
        simp [ad, Pi.single_apply]
      rw [e1, e2, g_inverse_lipschitz] at this
      exact this
    have ex : ad D.L ℚ x = ∑ i, x i • (D.L.c i).map (Int.cast : ℤ → ℚ) := rfl
    have nat_mul_exp_sub_one_le : ∀ w : vec_2 D.n ℚ, ad D.L ℚ w = ∑ i, w i • (D.L.c i).map (Int.cast : ℤ → ℚ) := fun _ => rfl
    rw [ex, Matrix.mul_sum, nat_mul_exp_sub_one_le, Finset.sum_mul]
    simp_rw [Matrix.mul_smul, hi, nat_mul_exp_sub_one_le, Finset.sum_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_mul_assoc, smul_smul, ← Finset.sum_smul]
    congr 1
    simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
  · have e : (matrix_degree_bounded.map_int_to_rat γ.1).map (Rat.cast : ℚ → ℝ) *ᵥ y = multiplicative_action_instance γ y := by
      simp only [multiplicative_action_instance]; congr 1 <;> ext i k <;> simp [matrix_degree_bounded.map_int_to_rat]
    rw [e]
    have : multiplicative_action_instance γ y ∈ multiplicative_action_instance γ '' affine_set D.L D.y₀ := ⟨y, hy, rfl⟩
    rwa [h.2] at this
end

section
variable {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) {K : galois_descent_framework.matrix_inverse_data D} (μ : main_structure_frame_derivation_lift K)
theorem mat_g_admits_automorphism (g : T.G) : ∃ π, μ.coprime_polynomial_existence (o.mat g) π := by
  obtain ⟨π', hp⟩ := μ.pull _ (P.submonoid_element_is_nonsingular (mat_det_nonzero o g))
  exact ⟨π', fun a => ⟨fun x => by rw [(hp a).1, P.map_ofReal_eq_coe], (hp a).2⟩⟩
theorem surjectivity_onto_cyclic_subgroup {C : D.galois_descent_data_approximation_admissibility} {m : T.main_structure_graded_algebra_evaluation_complex} (hm : Is o 1 C 3 m) {γ : gl_int D.n} (hγ : γ ∈ D.tag_of 3) :
    ∃ g ∈ m.Γ, o.mat g = matrix_degree_bounded.map_int_to_rat γ.1 := by
  have ha : γ ∈ stabilizer_subgroup_frame_derivation_lift D := cyclic_subgroup_le_stabilizer hγ
  have hb : γ⁻¹ ∈ stabilizer_subgroup_frame_derivation_lift D := (stabilizer_subgroup_frame_derivation_lift D).inv_mem ha
  have hk : matrix_degree_bounded.multiplier_structure D D 1 (matrix_degree_bounded.map_int_to_rat γ.1) := by
    refine ⟨one_pos, stabilizer_element_gives_hom ha, matrix_degree_bounded.map_int_to_rat γ⁻¹.1, stabilizer_element_gives_hom hb, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [matrix_degree_bounded.map_int_to_rat, matrix_degree_bounded.map_int_to_rat, ← matrix_mul_map_int_cast, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · rw [matrix_degree_bounded.map_int_to_rat, matrix_degree_bounded.map_int_to_rat, ← matrix_mul_map_int_cast, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · simp [matrix_degree_bounded.map_int_to_rat]
    · simp [matrix_degree_bounded.map_int_to_rat]
  obtain ⟨g, hg⟩ := (o.inj.2 _).2 ⟨1, hk⟩
  exact ⟨g, (hm.tag_of g).2 ⟨γ, hγ, by rw [one_mul, mul_one, hg]⟩, hg⟩
theorem power_preserves_degree {d : ℕ} {f : T.R} (h : T.cyclic_vector_property_cartan_subalgebra_spectral d f) (j : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral (d * j) (f ^ j) := by
  induction j with
  | zero => simpa using one_frame_derivation_lift
  | succ j ih => rw [pow_succ, Nat.mul_succ]; exact mul_frame_derivation_lift ih h
theorem invariant_element_span_property {C : D.galois_descent_data_approximation_admissibility} {m : T.main_structure_graded_algebra_evaluation_complex} (hm : Is o 1 C 3 m) (x : T.X) (a : μ.M) (ha : a ∈ μ.O (o.pr x))
    (hinv : ∀ γ ∈ m.Γ, ∀ π, μ.coprime_polynomial_existence (o.mat γ) π → π a = a) :
    ∃ g ∈ Submodule.span ℂ (ring_hom o μ '' {f | ∃ z, Val m.Γ x f z}), μ.val (o.pr x) g ≠ 0 ∧
      a * g ∈ Submodule.span ℂ (ring_hom o μ '' {f | ∃ z, Val m.Γ x f z}) := by
  classical
  have hy := pr_maps_into_D_X_frame_derivation_lift o x
  have hfix : ∀ γ ∈ D.tag_of 3, ∀ x' ∈ D.X, a ∈ μ.O x' → a ∈ μ.O (multiplicative_action_instance γ x') →
      μ.val (multiplicative_action_instance γ x') a = μ.val x' a := by
    intro γ hγ x' hx' h1 h2
    obtain ⟨g, hg, h_matrix_def⟩ := surjectivity_onto_cyclic_subgroup o hm hγ
    obtain ⟨π, hp⟩ := mat_g_admits_automorphism o μ g
    have e : map_to_real_x (o.mat g) *ᵥ x' = multiplicative_action_instance γ x' := by
      rw [h_matrix_def]; simp only [multiplicative_action_instance]; congr 1 <;> ext i k <;> simp [map_to_real_x, matrix_degree_bounded.map_int_to_rat]
    have fa := hinv g hg π hp
    have m1 : π a ∈ μ.O x' := ((hp a).2 x' hx').1.2 (e ▸ h2)
    rw [← e, ← ((hp a).2 x' hx').2 m1, fa]
  obtain ⟨j, f, g, hf, hg, gy, complex_sign_to_zmod2⟩ := μ.lifted_char_poly_eval 3 T.k (by norm_num) (by norm_num) T.kpos _ hy a ha hfix
  obtain ⟨l, c, F, hF, in_tsch_eval⟩ := (o.theta_specialization 3 j f (by norm_num)).1 hf
  obtain ⟨l', c', G, hG, h_g_dominates⟩ := (o.theta_specialization 3 j g (by norm_num)).1 hg
  have algebraic_hom_extends_from_generators : ∀ {H : T.R}, (∀ a', ∀ γ ∈ D.tag_of 3, o.mat a' = matrix_degree_bounded.map_int_to_rat γ.1 → T.ρ a' H = H) → H ∈ T.span_implies m.Γ :=
    fun h g' hg' => by
      obtain ⟨γ, hγ, e⟩ := (hm.tag_of g').1 hg'
      exact h g' γ hγ (by rw [one_mul, mul_one] at e; exact e)
  obtain ⟨kappa_witness, h_nonneg_expression⟩ : ∃ i, T.ev x (m.z i) ≠ 0 := by
    obtain ⟨⟨c0, hc0, hsupp⟩, -⟩ := (m.special_mu_set fun i => T.ev x (m.z i)).1 ⟨x, rfl⟩
    have g_leq_g_g : c0 ≠ 0 := by
      rintro rfl
      have := m.degree_eq_e.2 0 hc0
      simp at this
      exact (ne_of_lt m.degree_eq_e.1) this
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 g_leq_g_g
    exact ⟨i, hsupp i hi⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : T.cyclic_vector_property_cartan_subalgebra_spectral j (m.z kappa_witness ^ j) := by simpa using power_preserves_degree (m.integer_matrix_one kappa_witness) j
  have h_rho_fixes_z : m.z kappa_witness ∈ T.span_implies m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨kappa_witness, rfl⟩)
  have holds_op_norm_ind : m.z kappa_witness ^ j ∈ T.span_implies m.Γ := fun g' hg' => by rw [map_pow, h_rho_fixes_z g' hg']
  have global_reachable_set : T.ev x (m.z kappa_witness ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h_nonneg_expression
  have edge_valuation_dichotomy : m.z kappa_witness ^ j ≠ 0 := fun h => global_reachable_set (by rw [h, map_zero])
  have x_tensor_mk : ∀ H, T.cyclic_vector_property_cartan_subalgebra_spectral j H → H ∈ T.span_implies m.Γ → ∃ b : T.F,
      Val m.Γ x b (T.ev x H / T.ev x (m.z kappa_witness ^ j)) ∧ represents_def b j H (m.z kappa_witness ^ j) := fun H hH h_def_2 => by
    obtain ⟨b, hb⟩ := (T.range_characterization_of_embedding _).2 ⟨j, H, m.z kappa_witness ^ j, hH, one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩
    exact ⟨b, ⟨j, H, h_def_2, m.z kappa_witness ^ j, holds_op_norm_ind, hH, one_point_weighted_sum_probabilistic_independence_bounds, global_reachable_set, by rw [hb]; exact div_mul_cancel₀ _ (nonzero_implies_nonzero edge_valuation_dichotomy),
      div_mul_cancel₀ _ global_reachable_set⟩, hH, one_point_weighted_sum_probabilistic_independence_bounds, edge_valuation_dichotomy, hb⟩
  choose scaled_basis_function hbF using fun i => x_tensor_mk (F i) (hF i).1 (algebraic_hom_extends_from_generators (hF i).2)
  choose bG hbG using fun i => x_tensor_mk (G i) (hG i).1 (algebraic_hom_extends_from_generators (hG i).2)
  have kernel_in_ideal : ∀ b, (∃ z, Val m.Γ x b z) →
      ring_hom o μ b ∈ Submodule.span ℂ (ring_hom o μ '' {f | ∃ z, Val m.Γ x f z}) :=
    fun b h => Submodule.subset_span ⟨b, h, rfl⟩
  have shift_preserves_span_pair := Submodule.sum_mem (Submodule.span ℂ (ring_hom o μ '' {f | ∃ z, Val m.Γ x f z}))
    (t := Finset.univ) (f := fun i => c' i • ring_hom o μ (bG i)) fun i _ => Submodule.smul_mem _ _ (kernel_in_ideal _ ⟨_, (hbG i).1⟩)
  have element_of_S_j := Submodule.sum_mem (Submodule.span ℂ (ring_hom o μ '' {f | ∃ z, Val m.Γ x f z}))
    (t := Finset.univ) (f := fun i => c i • ring_hom o μ (scaled_basis_function i)) fun i _ => Submodule.smul_mem _ _ (kernel_in_ideal _ ⟨_, (hbF i).1⟩)
  have evaluation_equivariance : ∀ x' ∈ D.X, eval_at_section o (m.z kappa_witness ^ j) x' ≠ 0 →
      mem_and_val μ x' (∑ i, c' i • ring_hom o μ (bG i)) (g x' / eval_at_section o (m.z kappa_witness ^ j) x') := fun x' hx' hz => by
    have := mem_and_val.height_sum_le_bounded_arithmetic_instances_3 hx' (fun i => (ring_hom_spec o μ _ (hbG i).2 x' hx' hz).smul hx' (c' i)) Finset.univ
    rw [h_g_dominates x' hx', Finset.sum_div]
    have e : ∑ i, c' i * T.ev (o.sec x') (G i) / eval_at_section o (m.z kappa_witness ^ j) x' =
        ∑ i, c' i * (eval_at_section o (G i) x' / eval_at_section o (m.z kappa_witness ^ j) x') :=
      Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [e]; exact this
  have bounded_polynomial_evaluation : ∀ x' ∈ D.X, eval_at_section o (m.z kappa_witness ^ j) x' ≠ 0 →
      mem_and_val μ x' (∑ i, c i • ring_hom o μ (scaled_basis_function i)) (f x' / eval_at_section o (m.z kappa_witness ^ j) x') := fun x' hx' hz => by
    have := mem_and_val.height_sum_le_bounded_arithmetic_instances_3 hx' (fun i => (ring_hom_spec o μ _ (hbF i).2 x' hx' hz).smul hx' (c i)) Finset.univ
    rw [in_tsch_eval x' hx', Finset.sum_div]
    have e : ∑ i, c i * T.ev (o.sec x') (F i) / eval_at_section o (m.z kappa_witness ^ j) x' =
        ∑ i, c i * (eval_at_section o (F i) x' / eval_at_section o (m.z kappa_witness ^ j) x') :=
      Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [e]; exact this
  have x_right_var : eval_at_section o (m.z kappa_witness ^ j) (o.pr x) ≠ 0 := by
    obtain ⟨s, hs⟩ := eval_pr_scalar_power o x
    rw [hs one_point_weighted_sum_probabilistic_independence_bounds]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) global_reachable_set
  have e : a * ∑ i, c' i • ring_hom o μ (bG i) = ∑ i, c i • ring_hom o μ (scaled_basis_function i) := by
    refine unique_frame_derivation_lift hy ?_
    filter_upwards [eval_eventually_nonzero μ one_point_weighted_sum_probabilistic_independence_bounds hy x_right_var, self_mem_nhdsWithin, ((μ.hom _ hy).2.2.2 a ha).2.2.1] with x' hz hX coeff_abs_le_x
    refine ⟨_, mem_and_val.mul hX (⟨coeff_abs_le_x, rfl⟩ : mem_and_val μ x' a (μ.val x' a)) (evaluation_equivariance x' hX hz), ?_⟩
    convert bounded_polynomial_evaluation x' hX hz using 1
    rw [← complex_sign_to_zmod2 x' hX coeff_abs_le_x, mul_div_assoc]
  exact ⟨_, shift_preserves_span_pair, by rw [(evaluation_equivariance _ hy x_right_var).2]; exact div_ne_zero gy x_right_var, e ▸ element_of_S_j⟩
end

section
variable {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) {K : galois_descent_framework.matrix_inverse_data D} (μ : main_structure_frame_derivation_lift K)
theorem stabilizer_element_realized_as_matrix {γ : gl_int D.n} (ha : γ ∈ stabilizer_subgroup_frame_derivation_lift D) : ∃ g, o.mat g = matrix_degree_bounded.map_int_to_rat γ.1 := by
  have hb : γ⁻¹ ∈ stabilizer_subgroup_frame_derivation_lift D := (stabilizer_subgroup_frame_derivation_lift D).inv_mem ha
  have hk : matrix_degree_bounded.multiplier_structure D D 1 (matrix_degree_bounded.map_int_to_rat γ.1) := by
    refine ⟨one_pos, stabilizer_element_gives_hom ha, matrix_degree_bounded.map_int_to_rat γ⁻¹.1, stabilizer_element_gives_hom hb, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [matrix_degree_bounded.map_int_to_rat, matrix_degree_bounded.map_int_to_rat, ← matrix_mul_map_int_cast, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · rw [matrix_degree_bounded.map_int_to_rat, matrix_degree_bounded.map_int_to_rat, ← matrix_mul_map_int_cast, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · simp [matrix_degree_bounded.map_int_to_rat]
    · simp [matrix_degree_bounded.map_int_to_rat]
  exact (o.inj.2 _).2 ⟨1, hk⟩
theorem algebra_element_evaluation_lift (q : algebraic_closure_Q_in_C) : ∃ e : T.F, represents_def e 0 (algebraMap algebraic_closure_Q_in_C T.R q) 1 ∧ ring_hom o μ e = algebraMap ℂ μ.M (q : ℂ) := by
  have hq : T.cyclic_vector_property_cartan_subalgebra_spectral 0 (algebraMap algebraic_closure_Q_in_C T.R q) := fun s x => by simp
  obtain ⟨e, he⟩ := (T.range_characterization_of_embedding _).2 ⟨0, algebraMap algebraic_closure_Q_in_C T.R q, 1, hq, one_frame_derivation_lift, rfl⟩
  have r : represents_def e 0 (algebraMap algebraic_closure_Q_in_C T.R q) 1 := ⟨hq, one_frame_derivation_lift, one_ne_zero, he⟩
  refine ⟨e, r, order_well_defined_frame_derivation_lift one_frame_derivation_lift one_frame_derivation_lift (by simp) rfl (ring_hom_spec o μ e r) fun y hy _ => ?_⟩
  rw [eval_at_section_one, div_one]
  have : eval_at_section o (algebraMap algebraic_closure_Q_in_C T.R q) y = (q : ℂ) := by simp [eval_at_section]
  rw [this]; exact mem_and_val.const hy _
theorem valuation_stability_under_group_action (a : T.F) : ∃ N, 0 < N ∧ 3 ∣ N ∧ ∀ γ ∈ D.tag_of N, ∀ x' ∈ D.X, ring_hom o μ a ∈ μ.O x' →
    ring_hom o μ a ∈ μ.O (multiplicative_action_instance γ x') → μ.val (multiplicative_action_instance γ x') (ring_hom o μ a) = μ.val x' (ring_hom o μ a) := by
  obtain ⟨j, F, G, r⟩ := every_element_representable a
  obtain ⟨A1, hA1, h1⟩ := T.cocycle_ray_open F
  obtain ⟨A2, hA2, h2⟩ := T.cocycle_ray_open G
  obtain ⟨M, hM, hM'⟩ := (o.op _).1 ((T.up A1 hA1).2.1 A2 hA2)
  refine ⟨3 * M, by omega, dvd_mul_right 3 M, fun γ hγ x' hx' h_coeff_eq_15 _ => ?_⟩
  have h_gamma_in_tag : γ ∈ D.tag_of M := by
    unfold data_bundle_almost_complex_lattice_automorphic.tag_of at hγ ⊢
    refine Subgroup.closure_mono ?_ hγ
    rintro δ ⟨h1, h2⟩
    exact ⟨h1, fun i k => dvd_trans (Int.natCast_dvd_natCast.2 (dvd_mul_left M 3)) (h2 i k)⟩
  obtain ⟨g, hg⟩ := stabilizer_element_realized_as_matrix o (cyclic_subgroup_le_stabilizer hγ)
  have bound_q_P : g ∈ A1 ⊓ A2 := hM' g γ h_gamma_in_tag hg
  have h_inv_mem : g⁻¹ ∈ A1 ⊓ A2 := inv_mem bound_q_P
  obtain ⟨π', hp⟩ := mat_g_admits_automorphism o μ g
  have q := equivariant_preservation_under_group_action o μ g hp r.1 r.2.1 (ring_hom_spec o μ a r)
  rw [h1 _ h_inv_mem.1, h2 _ h_inv_mem.2] at q
  have fix : π' (ring_hom o μ a) = ring_hom o μ a :=
    order_well_defined_frame_derivation_lift r.2.1 r.2.1 (mul_ne_zero r.2.2.1 r.2.2.1) rfl q (ring_hom_spec o μ a r)
  have e : map_to_real_x (o.mat g) *ᵥ x' = multiplicative_action_instance γ x' := by
    rw [hg]; simp only [multiplicative_action_instance]; congr 1 <;> ext i k <;> simp [map_to_real_x, matrix_degree_bounded.map_int_to_rat]
  have m1 : π' (ring_hom o μ a) ∈ μ.O x' := fix.symm ▸ h_coeff_eq_15
  rw [← e, ← ((hp _).2 x' hx').2 m1, fix]
theorem exists_linear_independent_decomposition {ι : Type} [Fintype ι] (u : ι → ℂ) : ∃ (r : ℕ) (w : Fin r → ℂ) (cf : ι → Fin r → algebraic_closure_Q_in_C),
    LinearIndependent algebraic_closure_Q_in_C w ∧ ∀ i, u i = ∑ k, (cf i k : ℂ) * w k := by
  classical
  set V := Submodule.span algebraic_closure_Q_in_C (Set.range u)
  haveI : FiniteDimensional algebraic_closure_Q_in_C V := FiniteDimensional.span_of_finite algebraic_closure_Q_in_C (Set.finite_range u)
  let b := Module.finBasis algebraic_closure_Q_in_C V
  refine ⟨_, fun k => (b k : ℂ), fun i k => b.repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ k,
    b.linearIndependent.map' V.subtype V.ker_subtype, fun i => ?_⟩
  have := congrArg Subtype.val (b.sum_repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩)
  rw [Submodule.coe_sum] at this
  simp only [Submodule.coe_smul, Algebra.smul_def, IntermediateField.algebraMap_apply] at this
  exact this.symm
theorem sum_mul_distrib_rearrange {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] (W : κ → R) (data_structure_height_bounds_and_theta_series_approximation : ι → κ → R) (B : ι → R) (P : R) :
    ∑ k, W k * (P * ∑ i, data_structure_height_bounds_and_theta_series_approximation i k * B i) = P * ∑ i, (∑ k, data_structure_height_bounds_and_theta_series_approximation i k * W k) * B i := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
theorem predicate_preserved_under_sum {ι : Type} (s : Finset ι) {j : ℕ} {h : ι → T.R} (hh : ∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral j (h i)) : T.cyclic_vector_property_cartan_subalgebra_spectral j (∑ i ∈ s, h i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero_frame_derivation_lift j
  | cons i s m ih => rw [Finset.sum_cons]; exact add_frame_derivation_lift (hh i) ih
theorem sum_div_factor_out {ι : Type} [Fintype ι] {F : Type} [Field F] (u v : ι → F) (Z : F) :
    ∑ i, u i * (v i / Z) = (∑ i, u i * v i) / Z := by
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
theorem valuation_from_is_relation {C : D.galois_descent_data_approximation_admissibility} {m : T.main_structure_graded_algebra_evaluation_complex} (hm : Is o 1 C 3 m) {x : T.X} {a : T.F} {z : ℂ}
    (h : mem_and_val μ (o.pr x) (ring_hom o μ a) z) : Val ⊥ x a z := by
  classical
  have hy := pr_maps_into_D_X_frame_derivation_lift o x
  obtain ⟨N, hN, h3, hfix⟩ := valuation_stability_under_group_action o μ a
  obtain ⟨j, f, g, hf, hg, gy, complex_sign_to_zmod2⟩ := μ.lifted_char_poly_eval N T.k hN h3 T.kpos _ hy _ h.1 hfix
  obtain ⟨l, c, F, hF, in_tsch_eval⟩ := (o.theta_specialization N j f hN).1 hf
  obtain ⟨l', c', G, hG, h_g_dominates⟩ := (o.theta_specialization N j g hN).1 hg
  obtain ⟨kappa_witness, h_nonneg_expression⟩ : ∃ i, T.ev x (m.z i) ≠ 0 := by
    obtain ⟨⟨c0, hc0, hsupp⟩, -⟩ := (m.special_mu_set fun i => T.ev x (m.z i)).1 ⟨x, rfl⟩
    have g_leq_g_g : c0 ≠ 0 := by
      rintro rfl
      have := m.degree_eq_e.2 0 hc0
      simp at this
      exact (ne_of_lt m.degree_eq_e.1) this
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 g_leq_g_g
    exact ⟨i, hsupp i hi⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : T.cyclic_vector_property_cartan_subalgebra_spectral j (m.z kappa_witness ^ j) := by simpa using power_preserves_degree (m.integer_matrix_one kappa_witness) j
  have global_reachable_set : T.ev x (m.z kappa_witness ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h_nonneg_expression
  have edge_valuation_dichotomy : m.z kappa_witness ^ j ≠ 0 := fun h => global_reachable_set (by rw [h, map_zero])
  have x_tensor_mk : ∀ H, T.cyclic_vector_property_cartan_subalgebra_spectral j H → ∃ b : T.F, represents_def b j H (m.z kappa_witness ^ j) := fun H hH => by
    obtain ⟨b, hb⟩ := (T.range_characterization_of_embedding _).2 ⟨j, H, m.z kappa_witness ^ j, hH, one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩
    exact ⟨b, hH, one_point_weighted_sum_probabilistic_independence_bounds, edge_valuation_dichotomy, hb⟩
  choose scaled_basis_function hbF using fun i => x_tensor_mk (F i) (hF i).1
  choose bG hbG using fun i => x_tensor_mk (G i) (hG i).1
  have evaluation_equivariance : ∀ x' ∈ D.X, eval_at_section o (m.z kappa_witness ^ j) x' ≠ 0 →
      mem_and_val μ x' (∑ i, c' i • ring_hom o μ (bG i)) (g x' / eval_at_section o (m.z kappa_witness ^ j) x') := fun x' hx' hz => by
    have := mem_and_val.height_sum_le_bounded_arithmetic_instances_3 hx' (fun i => (ring_hom_spec o μ _ (hbG i) x' hx' hz).smul hx' (c' i)) Finset.univ
    rw [h_g_dominates x' hx', ← sum_div_factor_out]; exact this
  have bounded_polynomial_evaluation : ∀ x' ∈ D.X, eval_at_section o (m.z kappa_witness ^ j) x' ≠ 0 →
      mem_and_val μ x' (∑ i, c i • ring_hom o μ (scaled_basis_function i)) (f x' / eval_at_section o (m.z kappa_witness ^ j) x') := fun x' hx' hz => by
    have := mem_and_val.height_sum_le_bounded_arithmetic_instances_3 hx' (fun i => (ring_hom_spec o μ _ (hbF i) x' hx' hz).smul hx' (c i)) Finset.univ
    rw [in_tsch_eval x' hx', ← sum_div_factor_out]; exact this
  obtain ⟨s, hs⟩ := eval_pr_scalar_power o x
  have x_right_var : eval_at_section o (m.z kappa_witness ^ j) (o.pr x) ≠ 0 := by
    rw [hs one_point_weighted_sum_probabilistic_independence_bounds]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) global_reachable_set
  have identity_is_finite_morphism : ring_hom o μ a * ∑ i, c' i • ring_hom o μ (bG i) = ∑ i, c i • ring_hom o μ (scaled_basis_function i) := by
    refine unique_frame_derivation_lift hy ?_
    filter_upwards [eval_eventually_nonzero μ one_point_weighted_sum_probabilistic_independence_bounds hy x_right_var, self_mem_nhdsWithin, ((μ.hom _ hy).2.2.2 _ h.1).2.2.1] with x' hz hX coeff_abs_le_x
    refine ⟨_, mem_and_val.mul hX (⟨coeff_abs_le_x, rfl⟩ : mem_and_val μ x' (ring_hom o μ a) (μ.val x' (ring_hom o μ a))) (evaluation_equivariance x' hX hz), ?_⟩
    convert bounded_polynomial_evaluation x' hX hz using 1
    rw [← complex_sign_to_zmod2 x' hX coeff_abs_le_x, mul_div_assoc]
  obtain ⟨r, w, cf, h_indep_decomp, hu⟩ := exists_linear_independent_decomposition (Sum.elim c c')
  choose e_map_i_idempotent valued_unique_under_divisibility using fun q : algebraic_closure_Q_in_C => algebra_element_evaluation_lift o μ q
  have h_annihilator_div : ∀ k, a * ∑ i, e_map_i_idempotent (cf (Sum.inr i) k) * bG i - ∑ i, e_map_i_idempotent (cf (Sum.inl i) k) * scaled_basis_function i = 0 := by
    have := lin_indep_ring_hom o μ (Fin r) w (fun k => a * ∑ i, e_map_i_idempotent (cf (Sum.inr i) k) * bG i - ∑ i, e_map_i_idempotent (cf (Sum.inl i) k) * scaled_basis_function i)
      h_indep_decomp ?_
    · exact fun k => congrFun this k
    · simp only [Algebra.smul_def, map_sub, map_mul, map_sum, fun q => (valued_unique_under_divisibility q).2, mul_sub, Finset.sum_sub_distrib] at identity_is_finite_morphism ⊢
      have s1 := sum_mul_distrib_rearrange (fun k => algebraMap ℂ μ.M (w k)) (fun i k => algebraMap ℂ μ.M (cf (Sum.inr i) k : ℂ))
        (fun i => ring_hom o μ (bG i)) (ring_hom o μ a)
      have s2 := sum_mul_distrib_rearrange (fun k => algebraMap ℂ μ.M (w k)) (fun i k => algebraMap ℂ μ.M (cf (Sum.inl i) k : ℂ))
        (fun i => ring_hom o μ (scaled_basis_function i)) 1
      simp only [one_mul] at s2
      rw [s1, s2, sub_eq_zero]
      have hc' : ∀ i, algebraMap ℂ μ.M (c' i) =
          ∑ k, algebraMap ℂ μ.M (cf (Sum.inr i) k : ℂ) * algebraMap ℂ μ.M (w k) := fun i => by
        rw [show c' i = (Sum.elim c c') (Sum.inr i) from rfl, hu (Sum.inr i), map_sum]
        simp only [map_mul]
      have hc : ∀ i, algebraMap ℂ μ.M (c i) =
          ∑ k, algebraMap ℂ μ.M (cf (Sum.inl i) k : ℂ) * algebraMap ℂ μ.M (w k) := fun i => by
        rw [show c i = (Sum.elim c c') (Sum.inl i) from rfl, hu (Sum.inl i), map_sum]
        simp only [map_mul]
      simp only [hc, hc'] at identity_is_finite_morphism
      exact identity_is_finite_morphism
  have h_nonzero_eval_2 : ∃ k, ∑ i, (cf (Sum.inr i) k : ℂ) * eval_at_section o (G i) (o.pr x) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply gy
    rw [h_g_dominates _ hy]
    have e : ∀ i, c' i = ∑ k, (cf (Sum.inr i) k : ℂ) * w k := fun i => hu (Sum.inr i)
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc ∑ i, (cf (Sum.inr i) k : ℂ) * w k * T.ev (o.sec (o.pr x)) (G i)
        = w k * ∑ i, (cf (Sum.inr i) k : ℂ) * eval_at_section o (G i) (o.pr x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [eval_at_section]; ring
      _ = 0 := by rw [hc k, mul_zero]
  obtain ⟨k, hk⟩ := h_nonzero_eval_2
  have col_dot_symm : ∀ q : algebraic_closure_Q_in_C, T.cyclic_vector_property_cartan_subalgebra_spectral 0 (algebraMap algebraic_closure_Q_in_C T.R q) := fun q s x => by simp
  have hg' : T.cyclic_vector_property_cartan_subalgebra_spectral j (∑ i, algebraMap algebraic_closure_Q_in_C T.R (cf (Sum.inr i) k) * G i) :=
    predicate_preserved_under_sum _ fun i => zero_add j ▸ mul_frame_derivation_lift (col_dot_symm _) (hG i).1
  have hf' : T.cyclic_vector_property_cartan_subalgebra_spectral j (∑ i, algebraMap algebraic_closure_Q_in_C T.R (cf (Sum.inl i) k) * F i) :=
    predicate_preserved_under_sum _ fun i => zero_add j ▸ mul_frame_derivation_lift (col_dot_symm _) (hF i).1
  have h_galois_vec : ∀ {ι' : Type} [Fintype ι'] (q : ι' → algebraic_closure_Q_in_C) (H : ι' → T.R) (y' : vec_2 D.n ℝ),
      eval_at_section o (∑ i, algebraMap algebraic_closure_Q_in_C T.R (q i) * H i) y' = ∑ i, (q i : ℂ) * eval_at_section o (H i) y' := by
    intro ι' _ q H y'; simp [eval_at_section, map_sum, map_mul]
  have HE : ∀ q, T.φ (e_map_i_idempotent q) = T.ι (algebraMap algebraic_closure_Q_in_C T.R q) := fun q => by rw [(valued_unique_under_divisibility q).1.2.2.2, map_one, div_one]
  have t_is_divisible_by_p : represents_def (∑ i, e_map_i_idempotent (cf (Sum.inr i) k) * bG i) j (∑ i, algebraMap algebraic_closure_Q_in_C T.R (cf (Sum.inr i) k) * G i) (m.z kappa_witness ^ j) :=
    ⟨hg', one_point_weighted_sum_probabilistic_independence_bounds, edge_valuation_dichotomy, by simp only [map_sum, map_mul, HE, fun i => (hbG i).2.2.2]; rw [sum_div_factor_out]⟩
  have zeta_norm_bounds : represents_def (∑ i, e_map_i_idempotent (cf (Sum.inl i) k) * scaled_basis_function i) j (∑ i, algebraMap algebraic_closure_Q_in_C T.R (cf (Sum.inl i) k) * F i) (m.z kappa_witness ^ j) :=
    ⟨hf', one_point_weighted_sum_probabilistic_independence_bounds, edge_valuation_dichotomy, by simp only [map_sum, map_mul, HE, fun i => (hbF i).2.2.2]; rw [sum_div_factor_out]⟩
  have h_sub_eq_zero := sub_eq_zero.1 (h_annihilator_div k)
  have H_satisfies_conditions : T.ev x (∑ i, algebraMap algebraic_closure_Q_in_C T.R (cf (Sum.inr i) k) * G i) ≠ 0 := fun h0 => hk (by
    rw [← h_galois_vec, hs hg', h0, mul_zero])
  have idempotent_commutes_with_a := congrArg T.φ h_sub_eq_zero
  rw [map_mul, zeta_norm_bounds.2.2.2, t_is_divisible_by_p.2.2.2] at idempotent_commutes_with_a
  have h_morphism_3 := nonzero_implies_nonzero edge_valuation_dichotomy
  have v1 := ring_hom_spec o μ _ t_is_divisible_by_p _ hy x_right_var
  have v2 := ring_hom_spec o μ _ zeta_norm_bounds _ hy x_right_var
  rw [← h_sub_eq_zero, map_mul] at v2
  have v3 := (h.mul hy v1).2.symm.trans v2.2
  rw [hs hg', hs hf', hs one_point_weighted_sum_probabilistic_independence_bounds, mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero),
    mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero), ← mul_div_assoc, div_left_inj' (by simpa using global_reachable_set)] at v3
  refine ⟨j, _, fun g' h_in_radical => ?_, _, fun g' h_in_radical => ?_, hf', hg', H_satisfies_conditions, ?_, v3⟩
  · rw [Subgroup.mem_bot] at h_in_radical; subst h_in_radical; simp
  · rw [Subgroup.mem_bot] at h_in_radical; subst h_in_radical; simp
  · rw [← mul_div_assoc, div_left_inj' h_morphism_3] at idempotent_commutes_with_a
    exact idempotent_commutes_with_a
end

theorem main_existence_from_ring_homomorphism_hypotheses
    (co : ∀ {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (C : D.galois_descent_data_approximation_admissibility) (m : T.main_structure_graded_algebra_evaluation_complex), Is o 1 C 3 m → ∀ (K : galois_descent_framework.matrix_inverse_data D) (μ : main_structure_frame_derivation_lift K)
      (ψ : T.F →+* μ.M), (∀ x a z, Val ⊥ x a z → ψ a ∈ μ.O (o.pr x) ∧ μ.val (o.pr x) (ψ a) = z) → ∀ n (a : local_chart_structure_nonvanishing_interpolation m n),
        ∃ c : derivation_basis_structure μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.monotone_predicate_le x → c.structure_morphism (o.pr x))
    (cm : ∀ {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (C : D.galois_descent_data_approximation_admissibility) (m : T.main_structure_graded_algebra_evaluation_complex), Is o 1 C 3 m → ∀ x, D.matrix_entrywise_bounded_analytic (o.pr x) → polynomial_data_structure x) :
    good_matrix_product_closure := by
  intro T D o C m hm K μ
  exact ⟨ring_hom o μ, ⟨fun x a z => ⟨fun h => val_extension o μ h, fun h => valuation_from_is_relation o μ hm h⟩,
    fun ι _ z a li h0 => lin_indep_ring_hom o μ ι z a li h0, fun g π hπ => ring_hom_compatible_with_automorphism o μ g π hπ,
    fun x a ha hinv => invariant_element_span_property o μ hm x a ha hinv, fun n a => co o C m hm K μ _ (fun x a z h => val_extension o μ h) n a,
    fun x h => cm o C m hm x h, orbit_matrix_decomposition hm⟩⟩

theorem main_theorem_from_instances (wz : transfer_structure_congruence.nonvanishing_jacobian_condition) (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : F.special_element_in_closure) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) : good_matrix_product_closure :=
  main_existence_from_ring_homomorphism_hypotheses (fun _ _ _ hm _ _ _ smul_linear_map n a => ackermann_dominating_class.co hm smul_linear_map valuation_instance_unconditional_frame_derivation_lift wz n a)
    (fun _ _ _ hm x h => evaluation_ideal_algebraicity.monotone_sub property_N field_special_element_in_closure combined_symplectic_specialization_result (by norm_num) (by norm_num) hm x h)

end almost_complex_lattice_automorphic.evaluation_subspace
