import Mathlib
import Proofs.cyclotomic_quotient_cardinality
import Proofs.neille_polynomial_endomorphism

namespace invariant_function_structure

namespace artin_l_frobenius

namespace shift_operator_exact_sequences

variable {A : Type*} [AddCommGroup A]

private structure growth_data_sorting_network_permutation_bounds (X Y Z : Type*) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] where
  f : X →+ Y
  g : Y →+ Z
  hf : Function.Injective f
  hg : Function.Surjective g
  hfg : Function.Exact f g
  proportional_to_algebraic : X →+ X
  integral_fixed_point_structure : X →+ X
  PB : Y →+ Y
  polynomial_ideal_evaluation : Y →+ Y
  expressible_by_small_circuit : Z →+ Z
  unbounded_inductive_solvability_transcendence_main_conjectures : Z →+ Z
  polynomial_expression_quadratic_form_packing_bounds : ∀ a, f (proportional_to_algebraic a) = PB (f a)
  eval_mv_poly_times_discriminant_power : ∀ a, f (integral_fixed_point_structure a) = polynomial_ideal_evaluation (f a)
  seq_E2_toM : ∀ b, g (PB b) = expressible_by_small_circuit (g b)
  seq_E4_toM : ∀ b, g (polynomial_ideal_evaluation b) = unbounded_inductive_solvability_transcendence_main_conjectures (g b)
  pb_eval_zero : ∀ b, PB (polynomial_ideal_evaluation b) = 0
  ideal_eval_vanishes : ∀ b, polynomial_ideal_evaluation (PB b) = 0

namespace growth_data_sorting_network_permutation_bounds

private def swap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) : growth_data_sorting_network_permutation_bounds X Y Z where
  f := K.f
  g := K.g
  hf := K.hf
  hg := K.hg
  hfg := K.hfg
  proportional_to_algebraic := K.integral_fixed_point_structure
  integral_fixed_point_structure := K.proportional_to_algebraic
  PB := K.polynomial_ideal_evaluation
  polynomial_ideal_evaluation := K.PB
  expressible_by_small_circuit := K.unbounded_inductive_solvability_transcendence_main_conjectures
  unbounded_inductive_solvability_transcendence_main_conjectures := K.expressible_by_small_circuit
  polynomial_expression_quadratic_form_packing_bounds := K.eval_mv_poly_times_discriminant_power
  eval_mv_poly_times_discriminant_power := K.polynomial_expression_quadratic_form_packing_bounds
  seq_E2_toM := K.seq_E4_toM
  seq_E4_toM := K.seq_E2_toM
  pb_eval_zero := K.ideal_eval_vanishes
  ideal_eval_vanishes := K.pb_eval_zero

private def ker_induced_hom {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) : K.proportional_to_algebraic.ker →+ K.PB.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.f (x : X), by
    rw [AddMonoidHom.mem_ker, ← K.polynomial_expression_quadratic_form_packing_bounds, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.f (x : X) y))

private def ker_pb_to_ker_g {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) : K.PB.ker →+ K.expressible_by_small_circuit.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.g (x : Y), by
    rw [AddMonoidHom.mem_ker, ← K.seq_E2_toM, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.g (x : Y) y))

private def quotient_ker_map_first {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) :
    (K.proportional_to_algebraic.ker ⧸ K.integral_fixed_point_structure.range.addSubgroupOf K.proportional_to_algebraic.ker) →+
      (K.PB.ker ⧸ K.polynomial_ideal_evaluation.range.addSubgroupOf K.PB.ker) :=
  QuotientAddGroup.map _ _ K.ker_induced_hom (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.f a, by rw [← K.eval_mv_poly_times_discriminant_power, ha]; rfl⟩)

private def group_mem_map_ring_hom {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) :
    (K.PB.ker ⧸ K.polynomial_ideal_evaluation.range.addSubgroupOf K.PB.ker) →+
      (K.expressible_by_small_circuit.ker ⧸ K.unbounded_inductive_solvability_transcendence_main_conjectures.range.addSubgroupOf K.expressible_by_small_circuit.ker) :=
  QuotientAddGroup.map _ _ K.ker_pb_to_ker_g (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.g a, by rw [← K.seq_E4_toM, ha]; rfl⟩)

private theorem zmod_lift_decomposition {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) (c : K.expressible_by_small_circuit.ker) :
    ∃ p : X × Y, K.g p.2 = c ∧ K.f p.1 = K.PB p.2 := by
  obtain ⟨b, hb⟩ := K.hg c
  have h0 : K.g (K.PB b) = 0 := by rw [K.seq_E2_toM, hb, AddMonoidHom.mem_ker.mp c.2]
  obtain ⟨a, ha⟩ := (K.hfg (K.PB b)).mp h0
  exact ⟨(a, b), hb, ha⟩

private theorem mem_ker_of_compatibility {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) (a : X) (b : Y) (h : K.f a = K.PB b) :
    a ∈ K.integral_fixed_point_structure.ker := by
  rw [AddMonoidHom.mem_ker]
  apply K.hf
  rw [K.eval_mv_poly_times_discriminant_power, h, K.ideal_eval_vanishes, map_zero]

private theorem diff_in_range_of_same_g {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) (a a' : X) (b b' : Y) (hb : K.g b = K.g b')
    (ha : K.f a = K.PB b) (ha' : K.f a' = K.PB b') : a - a' ∈ K.proportional_to_algebraic.range := by
  have h0 : K.g (b - b') = 0 := by rw [map_sub, hb, sub_self]
  obtain ⟨x, hx⟩ := (K.hfg (b - b')).mp h0
  refine ⟨x, K.hf ?_⟩
  rw [K.polynomial_expression_quadratic_form_packing_bounds, hx, map_sub, map_sub, ha, ha']

private noncomputable def ker_g_quotient_map {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) (c : K.expressible_by_small_circuit.ker) :
    K.integral_fixed_point_structure.ker ⧸ K.proportional_to_algebraic.range.addSubgroupOf K.integral_fixed_point_structure.ker :=
  QuotientAddGroup.mk ⟨(Classical.choose (K.zmod_lift_decomposition c)).1,
    K.mem_ker_of_compatibility _ _ (Classical.choose_spec (K.zmod_lift_decomposition c)).2⟩

private theorem ker_g_quotient_map_spec {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) (c : K.expressible_by_small_circuit.ker) (a : X) (b : Y) (hb : K.g b = c)
    (ha : K.f a = K.PB b) :
    K.ker_g_quotient_map c = QuotientAddGroup.mk ⟨a, K.mem_ker_of_compatibility a b ha⟩ := by
  have hs := Classical.choose_spec (K.zmod_lift_decomposition c)
  unfold ker_g_quotient_map
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have := K.diff_in_range_of_same_g a _ b _ (hb.trans hs.1.symm) ha hs.2
  have e : (↑(-(⟨(Classical.choose (K.zmod_lift_decomposition c)).1,
      K.mem_ker_of_compatibility _ _ hs.2⟩ : K.integral_fixed_point_structure.ker) + ⟨a, K.mem_ker_of_compatibility a b ha⟩) : X) =
      a - (Classical.choose (K.zmod_lift_decomposition c)).1 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  rw [e]
  exact this

private noncomputable def ker_g_to_quotient_hom {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) :
    K.expressible_by_small_circuit.ker →+ (K.integral_fixed_point_structure.ker ⧸ K.proportional_to_algebraic.range.addSubgroupOf K.integral_fixed_point_structure.ker) :=
  AddMonoidHom.mk' K.ker_g_quotient_map (fun c c' => by
    have h1 := Classical.choose_spec (K.zmod_lift_decomposition c)
    have h2 := Classical.choose_spec (K.zmod_lift_decomposition c')
    rw [K.ker_g_quotient_map_spec (c + c') ((Classical.choose (K.zmod_lift_decomposition c)).1 +
      (Classical.choose (K.zmod_lift_decomposition c')).1)
      ((Classical.choose (K.zmod_lift_decomposition c)).2 + (Classical.choose (K.zmod_lift_decomposition c')).2)
      (by rw [map_add, h1.1, h2.1]; rfl) (by rw [map_add, map_add, h1.2, h2.2])]
    rfl)

private theorem ker_g_hom_coeq {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) (c : K.expressible_by_small_circuit.ker) : K.ker_g_to_quotient_hom c = K.ker_g_quotient_map c := rfl

private noncomputable def delta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) :
    (K.expressible_by_small_circuit.ker ⧸ K.unbounded_inductive_solvability_transcendence_main_conjectures.range.addSubgroupOf K.expressible_by_small_circuit.ker) →+
      (K.integral_fixed_point_structure.ker ⧸ K.proportional_to_algebraic.range.addSubgroupOf K.integral_fixed_point_structure.ker) :=
  QuotientAddGroup.lift _ K.ker_g_to_quotient_hom (by
    intro c hc
    rw [AddSubgroup.mem_addSubgroupOf] at hc
    obtain ⟨c', hc'⟩ := hc
    obtain ⟨b', hb'⟩ := K.hg c'
    rw [AddMonoidHom.mem_ker, ker_g_hom_coeq,
      K.ker_g_quotient_map_spec c 0 (K.polynomial_ideal_evaluation b') (by rw [K.seq_E4_toM, hb', hc']) (by rw [map_zero, K.pb_eval_zero])]
    rfl)


private theorem induced_map_on_ker_g_compat {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) (x : K.proportional_to_algebraic.ker) :
    K.quotient_ker_map_first (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.ker_induced_hom x) := rfl

private theorem induced_map_on_PB_ker_compat {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) (x : K.PB.ker) :
    K.group_mem_map_ring_hom (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.ker_pb_to_ker_g x) := rfl

private theorem delta_eq_ker_g_quotient_map {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) (c : K.expressible_by_small_circuit.ker) :
    K.delta (QuotientAddGroup.mk c) = K.ker_g_quotient_map c := rfl

private theorem exact_at_induced_maps {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) : Function.Exact K.quotient_ker_map_first K.group_mem_map_ring_hom := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    rw [induced_map_on_PB_ker_compat, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨c', hc'⟩ := h
    have norm_inv_two_complex_le_one : K.unbounded_inductive_solvability_transcendence_main_conjectures c' = K.g (x : Y) := hc'
    obtain ⟨b', hb'⟩ := K.hg c'
    have h0 : K.g ((x : Y) - K.polynomial_ideal_evaluation b') = 0 := by rw [map_sub, K.seq_E4_toM, hb', norm_inv_two_complex_le_one, sub_self]
    obtain ⟨a, ha⟩ := (K.hfg _).mp h0
    have hPa : K.proportional_to_algebraic a = 0 := K.hf (by
      rw [K.polynomial_expression_quadratic_form_packing_bounds, ha, map_sub, K.pb_eval_zero, AddMonoidHom.mem_ker.mp x.2, sub_zero, map_zero])
    refine ⟨QuotientAddGroup.mk ⟨a, hPa⟩, ?_⟩
    rw [induced_map_on_ker_g_compat, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    refine ⟨b', ?_⟩
    show K.polynomial_ideal_evaluation b' = -(K.f a) + (x : Y)
    rw [ha]
    abel
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [induced_map_on_ker_g_compat, induced_map_on_PB_ker_compat, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨0, ?_⟩
    show K.unbounded_inductive_solvability_transcendence_main_conjectures 0 = K.g (K.f (a : X))
    rw [map_zero, (K.hfg (K.f (a : X))).mpr ⟨a, rfl⟩]

private theorem exact_at_delta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) : Function.Exact K.group_mem_map_ring_hom K.delta := by
  intro y
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hs := Classical.choose_spec (K.zmod_lift_decomposition c)
  constructor
  · intro h
    rw [delta_eq_ker_g_quotient_map, K.ker_g_quotient_map_spec c _ _ hs.1 hs.2, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨a'', ha''⟩ := h
    have main_implication_one_holds_number_theoretic_transfer : K.proportional_to_algebraic a'' = (Classical.choose (K.zmod_lift_decomposition c)).1 := ha''
    have existence_of_differentiable_determinant_function : (Classical.choose (K.zmod_lift_decomposition c)).2 - K.f a'' ∈ K.PB.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ← K.polynomial_expression_quadratic_form_packing_bounds, main_implication_one_holds_number_theoretic_transfer, hs.2, sub_self]
    refine ⟨QuotientAddGroup.mk ⟨_, existence_of_differentiable_determinant_function⟩, ?_⟩
    rw [induced_map_on_PB_ker_compat]
    congr 1
    apply Subtype.ext
    show K.g ((Classical.choose (K.zmod_lift_decomposition c)).2 - K.f a'') = c
    rw [map_sub, hs.1, (K.hfg _).mpr ⟨a'', rfl⟩, sub_zero]
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [induced_map_on_PB_ker_compat, delta_eq_ker_g_quotient_map,
      K.ker_g_quotient_map_spec _ 0 (b : Y) rfl (by rw [map_zero, AddMonoidHom.mem_ker.mp b.2])]
    rfl

private theorem exact_at_delta_swap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : growth_data_sorting_network_permutation_bounds X Y Z) : Function.Exact K.delta K.swap.quotient_ker_map_first := by
  intro y
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    have h2 := (induced_map_on_ker_g_compat K.swap a).symm.trans h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h2
    obtain ⟨b, hb⟩ := h2
    have hb' : K.f (a : X) = K.PB b := hb.symm
    have hc : K.g b ∈ K.expressible_by_small_circuit.ker := by
      rw [AddMonoidHom.mem_ker, ← K.seq_E2_toM, ← hb', (K.hfg _).mpr ⟨_, rfl⟩]
    refine ⟨QuotientAddGroup.mk ⟨K.g b, hc⟩, ?_⟩
    rw [delta_eq_ker_g_quotient_map, K.ker_g_quotient_map_spec _ (a : X) b rfl hb']
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hs := Classical.choose_spec (K.zmod_lift_decomposition c)
    rw [delta_eq_ker_g_quotient_map, K.ker_g_quotient_map_spec c _ _ hs.1 hs.2]
    refine (induced_map_on_ker_g_compat K.swap ⟨(Classical.choose (K.zmod_lift_decomposition c)).1,
      K.mem_ker_of_compatibility _ _ hs.2⟩).trans ?_
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact ⟨(Classical.choose (K.zmod_lift_decomposition c)).2, hs.2.symm⟩

end growth_data_sorting_network_permutation_bounds

theorem snake_lemma_periodic_exact {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (alg_equiv_3 : AddMonoid.End B) (local_branch_valid : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = alg_equiv_3 (f a)) (h_succ_embedding : ∀ b, g (alg_equiv_3 b) = local_branch_valid (g b))
    (hA : σA ^ n = 1) (hB : alg_equiv_3 ^ n = 1) (hC : local_branch_valid ^ n = 1) :
    ∃ (f₀ : quotient_ker_one_minus_sigma_mod_range σA n →+ quotient_ker_one_minus_sigma_mod_range alg_equiv_3 n) (f₁ : quotient_ker_one_minus_sigma_mod_range alg_equiv_3 n →+ quotient_ker_one_minus_sigma_mod_range local_branch_valid n) (f₂ : quotient_ker_one_minus_sigma_mod_range local_branch_valid n →+ quotient_ker_sum_mod_range_one_minus_sigma σA n)
      (f₃ : quotient_ker_sum_mod_range_one_minus_sigma σA n →+ quotient_ker_sum_mod_range_one_minus_sigma alg_equiv_3 n) (f₄ : quotient_ker_sum_mod_range_one_minus_sigma alg_equiv_3 n →+ quotient_ker_sum_mod_range_one_minus_sigma local_branch_valid n) (f₅ : quotient_ker_sum_mod_range_one_minus_sigma local_branch_valid n →+ quotient_ker_one_minus_sigma_mod_range σA n),
      Function.Exact f₀ f₁ ∧ Function.Exact f₁ f₂ ∧ Function.Exact f₂ f₃ ∧
      Function.Exact f₃ f₄ ∧ Function.Exact f₄ f₅ ∧ Function.Exact f₅ f₀ := by
  have hpf : ∀ (i : ℕ) (a : A), f ((σA ^ i) a) = (alg_equiv_3 ^ i) (f a) := by
    intro i
    induction i with
    | zero => intro a; rfl
    | succ i ih =>
      intro a
      rw [pow_succ', pow_succ']
      exact (hfσ _).trans (congrArg alg_equiv_3 (ih a))
  have hpg : ∀ (i : ℕ) (b : B), g ((alg_equiv_3 ^ i) b) = (local_branch_valid ^ i) (g b) := by
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih =>
      intro b
      rw [pow_succ', pow_succ']
      exact (h_succ_embedding _).trans (congrArg local_branch_valid (ih b))
  have approximation_bound_transfer : ∀ (m : ℕ) (x : _), f ((∑ i ∈ Finset.range m, σA ^ i) x) =
      (∑ i ∈ Finset.range m, alg_equiv_3 ^ i) (f x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero f
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show f ((∑ i ∈ Finset.range m, σA ^ i) x + (σA ^ m) x) =
        (∑ i ∈ Finset.range m, alg_equiv_3 ^ i) (f x) + (alg_equiv_3 ^ m) (f x)
      rw [map_add, ih, hpf]
  have hsg : ∀ (m : ℕ) (x : _), g ((∑ i ∈ Finset.range m, alg_equiv_3 ^ i) x) =
      (∑ i ∈ Finset.range m, local_branch_valid ^ i) (g x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero g
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show g ((∑ i ∈ Finset.range m, alg_equiv_3 ^ i) x + (alg_equiv_3 ^ m) x) =
        (∑ i ∈ Finset.range m, local_branch_valid ^ i) (g x) + (local_branch_valid ^ m) (g x)
      rw [map_add, ih, hpg]
  let K : growth_data_sorting_network_permutation_bounds A B C :=
    { f := f, g := g, hf := hf, hg := hg, hfg := hfg
      proportional_to_algebraic := ((1 - σA : AddMonoid.End A) : A →+ A)
      integral_fixed_point_structure := (sum_of_iterated_endomorphism σA n : A →+ A)
      PB := ((1 - alg_equiv_3 : AddMonoid.End B) : B →+ B)
      polynomial_ideal_evaluation := (sum_of_iterated_endomorphism alg_equiv_3 n : B →+ B)
      expressible_by_small_circuit := ((1 - local_branch_valid : AddMonoid.End C) : C →+ C)
      unbounded_inductive_solvability_transcendence_main_conjectures := (sum_of_iterated_endomorphism local_branch_valid n : C →+ C)
      polynomial_expression_quadratic_form_packing_bounds := fun a => by
        show f (a - σA a) = f a - alg_equiv_3 (f a)
        rw [map_sub, hfσ]
      eval_mv_poly_times_discriminant_power := fun a => approximation_bound_transfer n a
      seq_E2_toM := fun b => by
        show g (b - alg_equiv_3 b) = g b - local_branch_valid (g b)
        rw [map_sub, h_succ_embedding]
      seq_E4_toM := fun b => hsg n b
      pb_eval_zero := fun b => neille_poly_range_in_ker_of_one_minus_sigma alg_equiv_3 n hB ⟨b, rfl⟩
      ideal_eval_vanishes := fun b => one_minus_sigma_range_in_neille_poly_kernel alg_equiv_3 n hB ⟨b, rfl⟩ }
  exact ⟨K.quotient_ker_map_first, K.group_mem_map_ring_hom, K.delta, K.swap.quotient_ker_map_first, K.swap.group_mem_map_ring_hom, K.swap.delta, K.exact_at_induced_maps,
    K.exact_at_delta, K.exact_at_delta_swap, K.swap.exact_at_induced_maps, K.swap.exact_at_delta, K.swap.exact_at_delta_swap⟩

end shift_operator_exact_sequences

end artin_l_frobenius

end invariant_function_structure
