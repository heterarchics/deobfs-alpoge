module

public import Proofs.approximation_limit_structure

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient

variable {ρ κ ρ' κ' t_aux type_var : Type} {I : Finset Nat_index_type} {E : Finset ℝ}

theorem add_preserves_property_q [DecidableEq ρ] [DecidableEq ρ'] {Q : path_x Nat_index_type → Prop} {s : zeta_measure_structure Nat_index_type ρ κ}
    {s' : zeta_measure_structure Nat_index_type ρ' κ'}
    (hs : s.is_basis_x Q) (hs' : s'.is_basis_x Q) : (s.height_sum_le_bounded_arithmetic_instances_3 s').is_basis_x Q := by
  refine ⟨by rintro (i | i) <;> [exact hs.1 i; exact hs'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, by rintro (_ | _) <;> simp [zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, by rintro (_ | _) <;> simp [zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, hi]⟩

theorem indexed_family_preserves_Q [DecidableEq ρ] {Q : path_x Nat_index_type → Prop} {x : ρ → path_x Nat_index_type} (hx : ∀ j, Q (x j))
    (β : ρ → ℝ) :
    (zeta_measure_structure.sup_of_scaled_elements x β).is_basis_x Q := by
  exact ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

structure structure_equivalence_section_bundle_quotient (s : zeta_measure_structure Nat_index_type ρ κ) (s' : zeta_measure_structure Nat_index_type ρ' κ') (e : ρ → ρ') (g : κ → κ') : Prop where
  v : ∀ j i, s.v j i = s'.v (e j) (g i)
  x : ∀ i, s.x i = s'.x (g i)
  β : ∀ i, s.β i = s'.β (g i)

theorem structure_equivalence_section_bundle_quotient.height_sum_le_bounded_arithmetic_instances_3 {ρ₁ κ₁ rho_one_type h_key_4 : Type} {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} {t : zeta_measure_structure Nat_index_type ρ₁ κ₁}
    {t' : zeta_measure_structure Nat_index_type rho_one_type h_key_4} {e : ρ → ρ'} {g : κ → κ'} {e₁ : ρ₁ → rho_one_type} {g₁ : κ₁ → h_key_4}
    (h : structure_equivalence_section_bundle_quotient s s' e g)
    (h₁ : structure_equivalence_section_bundle_quotient t t' e₁ g₁) : structure_equivalence_section_bundle_quotient (s.height_sum_le_bounded_arithmetic_instances_3 t) (s'.height_sum_le_bounded_arithmetic_instances_3 t') (Sum.map e e₁) (Sum.map g g₁) := by
  constructor <;> (rintro (_ | _) <;> try rintro (_ | _)) <;>
    simp [zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, h.v, h₁.v, h.x, h₁.x, h.β, h₁.β]

theorem structure_equivalence_section_bundle_quotient.identity_2 (s : zeta_measure_structure Nat_index_type ρ κ) : structure_equivalence_section_bundle_quotient s s id id := by
  exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem structure_equivalence_section_bundle_quotient.le [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : functional_on_states_type Nat_index_type} (hf : matrix_reduction_property I E f) {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} (hs : s.is_basis_x
    (modular_action_structure I E))
    (hs' : s'.is_basis_x (modular_action_structure I E)) {e : ρ ≃ ρ'} {g : κ → κ'} (h : structure_equivalence_section_bundle_quotient s s' e g) : f s ≤ f s' := by
  classical
  refine hf s' s ((1 : Matrix ρ' ρ' ℤ).submatrix e (Equiv.refl ρ'))
    ((1 : Matrix ρ' ρ' ℤ).submatrix (Equiv.refl ρ') e)
    ((1 : Matrix κ' κ' ℤ).submatrix (Equiv.refl κ') g) hs' hs ?_ ?_ ?_ fun i' i hq => ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
    ext j i
    exact h.v j i
  · simp [Matrix.one_apply] at hq
    subst hq
    exact ⟨(h.x i).symm, (h.β i).le⟩

def matroid_isomorphism (s : zeta_measure_structure Nat_index_type ρ κ) (s' : zeta_measure_structure Nat_index_type ρ' κ') : Prop := ∃ (e : ρ ≃ ρ') (g : κ ≃ κ'), structure_equivalence_section_bundle_quotient s s' e g

theorem matroid_isomorphism.identity_2 (s : zeta_measure_structure Nat_index_type ρ κ) : matroid_isomorphism s s := by
  exact ⟨.refl _, .refl _, .identity_2 s⟩

theorem matroid_isomorphism.symm {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} (h : matroid_isomorphism s s') : matroid_isomorphism s' s := by
  obtain ⟨e, g, h⟩ := h
  exact ⟨e.symm, g.symm, by constructor <;> simp [h.v, h.x, h.β]⟩

theorem matroid_isomorphism.trans {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} {s'' : zeta_measure_structure Nat_index_type t_aux type_var} (h : matroid_isomorphism s s')
    (h' : matroid_isomorphism s' s'') :
    matroid_isomorphism s s'' := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e', g', h'⟩ := h'
  exact ⟨e.trans e', g.trans g', fun j i => (h.v j i).trans (h'.v _ _),
    fun i => (h.x i).trans (h'.x _), fun i => (h.β i).trans (h'.β _)⟩

theorem matroid_isomorphism.height_sum_le_bounded_arithmetic_instances_3 {ρ₁ κ₁ rho_one_type h_key_4 : Type} {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} {t : zeta_measure_structure Nat_index_type ρ₁ κ₁}
    {t' : zeta_measure_structure Nat_index_type rho_one_type h_key_4} (h : matroid_isomorphism s s') (h₁ : matroid_isomorphism t t') : matroid_isomorphism (s.height_sum_le_bounded_arithmetic_instances_3 t) (s'.height_sum_le_bounded_arithmetic_instances_3 t') := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e₁, g₁, h₁⟩ := h₁
  exact ⟨e.sumCongr e₁, g.sumCongr g₁, h.height_sum_le_bounded_arithmetic_instances_3 h₁⟩

theorem pair_swap_equivalence (s : zeta_measure_structure Nat_index_type ρ κ) (s' : zeta_measure_structure Nat_index_type ρ' κ') : matroid_isomorphism (s.height_sum_le_bounded_arithmetic_instances_3 s') (s'.height_sum_le_bounded_arithmetic_instances_3 s) := by
  exact ⟨.sumComm _ _, .sumComm _ _, by rintro (_ | _) (_ | _) <;> rfl, by rintro (_ | _) <;> rfl,
    by rintro (_ | _) <;> rfl⟩

theorem pair_associativity_up_to_equivalence (s : zeta_measure_structure Nat_index_type ρ κ) (s' : zeta_measure_structure Nat_index_type ρ' κ') (s'' : zeta_measure_structure Nat_index_type t_aux type_var) :
    matroid_isomorphism ((s.height_sum_le_bounded_arithmetic_instances_3 s').height_sum_le_bounded_arithmetic_instances_3 s'') (s.height_sum_le_bounded_arithmetic_instances_3 (s'.height_sum_le_bounded_arithmetic_instances_3 s'')) := by
  exact ⟨.sumAssoc _ _ _, .sumAssoc _ _ _, by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl,
    by rintro ((_ | _) | _) <;> rfl, by rintro ((_ | _) | _) <;> rfl⟩

def multiplicative_map_preserves_nilpotent : zeta_measure_structure Nat_index_type Empty Empty := zeta_measure_structure.sup_of_scaled_elements Empty.elim Empty.elim

theorem unit_satisfies_Q {Q : path_x Nat_index_type → Prop} : multiplicative_map_preserves_nilpotent.is_basis_x Q := by
  exact ⟨nofun, nofun⟩

theorem unit_pair_left_identity (s : zeta_measure_structure Nat_index_type ρ κ) : matroid_isomorphism (multiplicative_map_preserves_nilpotent.height_sum_le_bounded_arithmetic_instances_3 s) s := by
  exact ⟨.emptySum _ _, .emptySum _ _,
    by rintro (_ | _) (_ | _) <;> first | rfl | exact ‹Empty›.elim,
    by rintro (i | _) <;> [exact i.elim; rfl], by rintro (i | _) <;> [exact i.elim; rfl]⟩

theorem matroid_isomorphism.eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : functional_on_states_type Nat_index_type} (hf : matrix_reduction_property I E f) {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} (hs : s.is_basis_x
    (modular_action_structure I E))
    (hs' : s'.is_basis_x (modular_action_structure I E)) (h : matroid_isomorphism s s') : f s = f s' := by
  obtain ⟨e', g', h'⟩ := h.symm
  obtain ⟨e, g, h⟩ := h
  exact (h.le hf hs hs').antisymm (h'.le hf hs' hs)

variable (I E) in
structure valid_section_bundle : Type 1 where
  {ρ : Type}
  {κ : Type}
  [h_fintype_7 : Fintype ρ]
  [h_decidable_eq_5 : DecidableEq ρ]
  [inst_fintype_kappa : Fintype κ]
  {s : zeta_measure_structure Nat_index_type ρ κ}
  valid : s.is_basis_x (modular_action_structure I E)

attribute [instance] valid_section_bundle.h_fintype_7 valid_section_bundle.h_decidable_eq_5 valid_section_bundle.inst_fintype_kappa

instance : Setoid (valid_section_bundle I E) := ⟨fun a b => matroid_isomorphism a.s b.s, fun a => matroid_isomorphism.identity_2 a.s, matroid_isomorphism.symm, matroid_isomorphism.trans⟩

variable (I E) in
def local_data_structure_local_embedding_approximation_2 : Type 1 := Quotient (inferInstance : Setoid (valid_section_bundle I E))

def zmod_char_group_homomorphism [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : zeta_measure_structure Nat_index_type ρ κ} (hs : s.is_basis_x
    (modular_action_structure I E)) : local_data_structure_local_embedding_approximation_2 I E :=
  Quotient.mk _ ⟨hs⟩

@[elab_as_elim]
theorem local_data_structure_local_embedding_approximation_2.lift_equiv {p : local_data_structure_local_embedding_approximation_2 I E → Prop} (a : local_data_structure_local_embedding_approximation_2 I E) (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ]
    {s : zeta_measure_structure Nat_index_type ρ κ} (hs : s.is_basis_x (modular_action_structure I E)), p (zmod_char_group_homomorphism hs)) : p a := by
  exact Quotient.inductionOn a fun b => h b.valid

instance : Add (local_data_structure_local_embedding_approximation_2 I E) :=
  ⟨Quotient.map₂ (fun a b => ⟨add_preserves_property_q a.valid b.valid⟩) fun _ _ h _ _ h' => matroid_isomorphism.height_sum_le_bounded_arithmetic_instances_3 h h'⟩

instance : Zero (local_data_structure_local_embedding_approximation_2 I E) := ⟨zmod_char_group_homomorphism unit_satisfies_Q⟩

theorem multiset_sum_additivity [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {s : zeta_measure_structure Nat_index_type ρ κ}
    {s' : zeta_measure_structure Nat_index_type ρ' κ'} (hs : s.is_basis_x (modular_action_structure I E)) (hs' : s'.is_basis_x (modular_action_structure I E)) :
    zmod_char_group_homomorphism hs + zmod_char_group_homomorphism hs' = zmod_char_group_homomorphism (add_preserves_property_q hs hs') := rfl

theorem local_data_structure_local_embedding_approximation_2.quotient_add_assoc (a b c : local_data_structure_local_embedding_approximation_2 I E) : a + b + c = a + (b + c) := by
  exact Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (pair_associativity_up_to_equivalence x.s y.s z.s)

theorem local_data_structure_local_embedding_approximation_2.quotient_add_comm (a b : local_data_structure_local_embedding_approximation_2 I E) : a + b = b + a := by
  exact Quotient.inductionOn₂ a b fun x y => Quotient.sound (pair_swap_equivalence x.s y.s)

theorem local_data_structure_local_embedding_approximation_2.additive_monoid_zero_left (a : local_data_structure_local_embedding_approximation_2 I E) : 0 + a = a := by
  exact Quotient.inductionOn a fun x => Quotient.sound (unit_pair_left_identity x.s)

instance : AddCommMonoid (local_data_structure_local_embedding_approximation_2 I E) where
  add_assoc := local_data_structure_local_embedding_approximation_2.quotient_add_assoc
  zero_add := local_data_structure_local_embedding_approximation_2.additive_monoid_zero_left
  add_zero a := (local_data_structure_local_embedding_approximation_2.quotient_add_comm a 0).trans (local_data_structure_local_embedding_approximation_2.additive_monoid_zero_left a)
  add_comm := local_data_structure_local_embedding_approximation_2.quotient_add_comm
  nsmul := nsmulRec

def eval_on_quotient (f : functional_on_states_type Nat_index_type) (a : local_data_structure_local_embedding_approximation_2 I E) : ℝ := f (Quotient.out a).s

theorem additive_hom_multiset_sum [Fintype ρ] [DecidableEq ρ] [Fintype κ] {f : functional_on_states_type Nat_index_type} (hf : matrix_reduction_property I E f)
    {s : zeta_measure_structure Nat_index_type ρ κ}
    (hs : s.is_basis_x (modular_action_structure I E)) : eval_on_quotient f (zmod_char_group_homomorphism hs) = f s := by
  exact matroid_isomorphism.eq hf (Quotient.out (zmod_char_group_homomorphism hs)).valid hs
    (Quotient.mk_out (s := inferInstance) (⟨hs⟩ : valid_section_bundle I E))

def reconstruct_function_from_quotient (Δ : local_data_structure_local_embedding_approximation_2 I E → ℝ) : functional_on_states_type Nat_index_type := fun {ρ κ} s =>
  Δ (@Classical.epsilon _ ⟨0⟩ fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ)
    (hs : s.is_basis_x (modular_action_structure I E)), a = zmod_char_group_homomorphism hs)

theorem additive_map_multiset_sum [Fintype ρ] [DecidableEq ρ] [Fintype κ] (Δ : local_data_structure_local_embedding_approximation_2 I E → ℝ) {s : zeta_measure_structure Nat_index_type ρ κ}
    (hs : s.is_basis_x (modular_action_structure I E)) : reconstruct_function_from_quotient Δ s = Δ (zmod_char_group_homomorphism hs) := by
  obtain ⟨_, _, _, hs', h⟩ := Classical.epsilon_spec (⟨zmod_char_group_homomorphism hs, _, _, _, hs, rfl⟩ : ∃ a : local_data_structure_local_embedding_approximation_2 I E,
    ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ) (hs : s.is_basis_x (modular_action_structure I E)), a = zmod_char_group_homomorphism hs)
  exact congrArg Δ (h.trans (Quotient.sound (matroid_isomorphism.identity_2 s)))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient
