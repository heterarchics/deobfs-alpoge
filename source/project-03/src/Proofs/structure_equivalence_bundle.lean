module

public import Proofs.ultrafilter_limit_entropy

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient

variable {ρ κ ρ' κ' t_aux type_var : Type} {I : Finset Nat_index_type} {E : Finset ℝ}

theorem valid_closed_under_join [DecidableEq ρ] [DecidableEq ρ'] {Q : path_x Nat_index_type → Prop} {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'}
    (hs : s.valid_basis_conditions Q) (hs' : s'.valid_basis_conditions Q) : (s.finsum_x s').valid_basis_conditions Q := by
  refine ⟨fun i => by cases i; exacts [hs.1 _, hs'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [zeta_function_structure.finsum_x, zeta_function_structure.transport_object, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [zeta_function_structure.finsum_x, zeta_function_structure.transport_object, hi]⟩

theorem satisfies_of_family [DecidableEq ρ] {Q : path_x Nat_index_type → Prop} {x : ρ → path_x Nat_index_type} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) :
    (zeta_function_structure.const_map_witt_vector_valuation_filtration_2 x β).valid_basis_conditions Q := ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

structure structure_equivalence_section_bundle_quotient (s : zeta_function_structure Nat_index_type ρ κ) (s' : zeta_function_structure Nat_index_type ρ' κ') (e : ρ → ρ') (g : κ → κ') : Prop where
  v : ∀ j i, s.v j i = s'.v (e j) (g i)
  x : ∀ i, s.x i = s'.x (g i)
  β : ∀ i, s.β i = s'.β (g i)

theorem structure_equivalence_section_bundle_quotient.finsum_x {ρ₁ κ₁ rho_one_type h_key_2 : Type} {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} {t : zeta_function_structure Nat_index_type ρ₁ κ₁}
    {t' : zeta_function_structure Nat_index_type rho_one_type h_key_2} {e : ρ → ρ'} {g : κ → κ'} {e₁ : ρ₁ → rho_one_type} {g₁ : κ₁ → h_key_2} (h : structure_equivalence_section_bundle_quotient s s' e g)
    (h₁ : structure_equivalence_section_bundle_quotient t t' e₁ g₁) : structure_equivalence_section_bundle_quotient (s.finsum_x t) (s'.finsum_x t') (Sum.map e e₁) (Sum.map g g₁) where
  v j i := by cases j <;> cases i; exacts [h.v _ _, rfl, rfl, h₁.v _ _]
  x i := by cases i; exacts [h.x _, h₁.x _]
  β i := by cases i; exacts [h.β _, h₁.β _]

theorem structure_equivalence_section_bundle_quotient.Le_refl (s : zeta_function_structure Nat_index_type ρ κ) : structure_equivalence_section_bundle_quotient s s id id := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem structure_equivalence_section_bundle_quotient.le [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : functional_on_states_type Nat_index_type} (hf : monotone_under_isomorphism I E f) {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} (hs : s.valid_basis_conditions (modular_action_structure I E))
    (hs' : s'.valid_basis_conditions (modular_action_structure I E)) {e : ρ ≃ ρ'} {g : κ → κ'} (h : structure_equivalence_section_bundle_quotient s s' e g) : f s ≤ f s' := by
  classical
  refine hf s' s ((1 : Matrix ρ' ρ' ℤ).submatrix e (Equiv.refl _)) ((1 : Matrix ρ' ρ' ℤ).submatrix (Equiv.refl _) e)
    ((1 : Matrix κ' κ' ℤ).submatrix (Equiv.refl _) g) hs' hs ?_ ?_ ?_ fun i i' hi => ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
    ext j i
    exact h.v j i
  · obtain rfl : i = g i' := by
      by_contra kernel_nonzero
      exact hi (Matrix.one_apply_ne kernel_nonzero)
    exact ⟨(h.x i').symm, (h.β i').le⟩

def structure_sigma_decomposition_and_lattice (s : zeta_function_structure Nat_index_type ρ κ) (s' : zeta_function_structure Nat_index_type ρ' κ') : Prop := ∃ (e : ρ ≃ ρ') (g : κ ≃ κ'), structure_equivalence_section_bundle_quotient s s' e g

theorem structure_sigma_decomposition_and_lattice.Le_refl (s : zeta_function_structure Nat_index_type ρ κ) : structure_sigma_decomposition_and_lattice s s := ⟨.refl _, .refl _, structure_equivalence_section_bundle_quotient.Le_refl s⟩

theorem structure_sigma_decomposition_and_lattice.symm {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} (h : structure_sigma_decomposition_and_lattice s s') : structure_sigma_decomposition_and_lattice s' s := by
  obtain ⟨e, g, h⟩ := h
  exact ⟨e.symm, g.symm, fun j i => by simp [h.v], fun i => by simp [h.x], fun i => by simp [h.β]⟩

theorem structure_sigma_decomposition_and_lattice.trans {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} {s'' : zeta_function_structure Nat_index_type t_aux type_var} (h : structure_sigma_decomposition_and_lattice s s') (h' : structure_sigma_decomposition_and_lattice s' s'') :
    structure_sigma_decomposition_and_lattice s s'' := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e', g', h'⟩ := h'
  exact ⟨e.trans e', g.trans g', fun j i => (h.v j i).trans (h'.v _ _), fun i => (h.x i).trans (h'.x _),
    fun i => (h.β i).trans (h'.β _)⟩

theorem structure_sigma_decomposition_and_lattice.finsum_x {ρ₁ κ₁ rho_one_type h_key_2 : Type} {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} {t : zeta_function_structure Nat_index_type ρ₁ κ₁}
    {t' : zeta_function_structure Nat_index_type rho_one_type h_key_2} (h : structure_sigma_decomposition_and_lattice s s') (h₁ : structure_sigma_decomposition_and_lattice t t') : structure_sigma_decomposition_and_lattice (s.finsum_x t) (s'.finsum_x t') := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e₁, g₁, h₁⟩ := h₁
  exact ⟨e.sumCongr e₁, g.sumCongr g₁, h.finsum_x h₁⟩

theorem structure_sum_comm (s : zeta_function_structure Nat_index_type ρ κ) (s' : zeta_function_structure Nat_index_type ρ' κ') : structure_sigma_decomposition_and_lattice (s.finsum_x s') (s'.finsum_x s) :=
  ⟨.sumComm _ _, .sumComm _ _, by rintro (j | j) (i | i) <;> rfl, by rintro (i | i) <;> rfl,
    by rintro (i | i) <;> rfl⟩

theorem structure_sum_assoc (s : zeta_function_structure Nat_index_type ρ κ) (s' : zeta_function_structure Nat_index_type ρ' κ') (s'' : zeta_function_structure Nat_index_type t_aux type_var) :
    structure_sigma_decomposition_and_lattice ((s.finsum_x s').finsum_x s'') (s.finsum_x (s'.finsum_x s'')) :=
  ⟨.sumAssoc _ _ _, .sumAssoc _ _ _, by rintro ((j | j) | j) ((i | i) | i) <;> rfl,
    by rintro ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl⟩

def valuation_trivial : zeta_function_structure Nat_index_type Empty Empty := zeta_function_structure.const_map_witt_vector_valuation_filtration_2 Empty.elim Empty.elim

theorem empty_structure_satisfies_any {Q : path_x Nat_index_type → Prop} : valuation_trivial.valid_basis_conditions Q := satisfies_of_family (fun j => j.elim) _

theorem empty_structure_sum_left_identity (s : zeta_function_structure Nat_index_type ρ κ) : structure_sigma_decomposition_and_lattice (valuation_trivial.finsum_x s) s :=
  ⟨.emptySum _ _, .emptySum _ _, by rintro (⟨⟨⟩⟩ | j) (⟨⟨⟩⟩ | i); rfl, by rintro (⟨⟨⟩⟩ | i); rfl,
    by rintro (⟨⟨⟩⟩ | i); rfl⟩

theorem structure_sigma_decomposition_and_lattice.eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : functional_on_states_type Nat_index_type} (hf : monotone_under_isomorphism I E f) {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} (hs : s.valid_basis_conditions (modular_action_structure I E))
    (hs' : s'.valid_basis_conditions (modular_action_structure I E)) (h : structure_sigma_decomposition_and_lattice s s') : f s = f s' := by
  obtain ⟨_, _, h₁⟩ := h.symm
  obtain ⟨_, _, h₂⟩ := h
  exact le_antisymm (h₂.le hf hs hs') (h₁.le hf hs' hs)

variable (I E) in
structure valid_section_bundle : Type 1 where
  {ρ : Type}
  {κ : Type}
  [h_fintype_7 : Fintype ρ]
  [h_decidable_eq_5 : DecidableEq ρ]
  [inst_fintype_kappa : Fintype κ]
  {s : zeta_function_structure Nat_index_type ρ κ}
  valid : s.valid_basis_conditions (modular_action_structure I E)

attribute [instance] valid_section_bundle.h_fintype_7 valid_section_bundle.h_decidable_eq_5 valid_section_bundle.inst_fintype_kappa

instance : Setoid (valid_section_bundle I E) := ⟨fun a b => structure_sigma_decomposition_and_lattice a.s b.s, fun a => structure_sigma_decomposition_and_lattice.Le_refl a.s, structure_sigma_decomposition_and_lattice.symm, structure_sigma_decomposition_and_lattice.trans⟩

variable (I E) in
def local_data_structure_local_embedding_approximation_2 : Type 1 := Quotient (inferInstance : Setoid (valid_section_bundle I E))

def mk_word [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : zeta_function_structure Nat_index_type ρ κ} (hs : s.valid_basis_conditions (modular_action_structure I E)) : local_data_structure_local_embedding_approximation_2 I E :=
  Quotient.mk _ ⟨hs⟩

@[elab_as_elim]
theorem local_data_structure_local_embedding_approximation_2.ite_one_zero {p : local_data_structure_local_embedding_approximation_2 I E → Prop} (a : local_data_structure_local_embedding_approximation_2 I E) (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : zeta_function_structure Nat_index_type ρ κ} (hs : s.valid_basis_conditions (modular_action_structure I E)), p (mk_word hs)) : p a :=
  Quotient.inductionOn a fun a => h a.valid

instance : Add (local_data_structure_local_embedding_approximation_2 I E) :=
  ⟨Quotient.map₂ (fun a b => ⟨valid_closed_under_join a.valid b.valid⟩) fun _ _ h _ _ h' => structure_sigma_decomposition_and_lattice.finsum_x h h'⟩

instance : Zero (local_data_structure_local_embedding_approximation_2 I E) := ⟨mk_word empty_structure_satisfies_any⟩

theorem add_mk_quotient [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : zeta_function_structure Nat_index_type ρ κ}
    {s' : zeta_function_structure Nat_index_type ρ' κ'} (hs : s.valid_basis_conditions (modular_action_structure I E)) (hs' : s'.valid_basis_conditions (modular_action_structure I E)) :
    mk_word hs + mk_word hs' = mk_word (valid_closed_under_join hs hs') := rfl

theorem local_data_structure_local_embedding_approximation_2.add_assoc_quotient (a b c : local_data_structure_local_embedding_approximation_2 I E) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound (structure_sum_assoc _ _ _)

theorem local_data_structure_local_embedding_approximation_2.add_comm_quotient (a b : local_data_structure_local_embedding_approximation_2 I E) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun _ _ => Quotient.sound (structure_sum_comm _ _)

theorem local_data_structure_local_embedding_approximation_2.zero_add_quotient (a : local_data_structure_local_embedding_approximation_2 I E) : 0 + a = a := Quotient.inductionOn a fun _ => Quotient.sound (empty_structure_sum_left_identity _)

instance : AddCommMonoid (local_data_structure_local_embedding_approximation_2 I E) where
  add_assoc := local_data_structure_local_embedding_approximation_2.add_assoc_quotient
  zero_add := local_data_structure_local_embedding_approximation_2.zero_add_quotient
  add_zero a := (local_data_structure_local_embedding_approximation_2.add_comm_quotient a 0).trans (local_data_structure_local_embedding_approximation_2.zero_add_quotient a)
  add_comm := local_data_structure_local_embedding_approximation_2.add_comm_quotient
  nsmul := nsmulRec

def eval_on_quotient (f : functional_on_states_type Nat_index_type) (a : local_data_structure_local_embedding_approximation_2 I E) : ℝ := f (Quotient.out a).s

theorem eval_mk_quotient_eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] {f : functional_on_states_type Nat_index_type} (hf : monotone_under_isomorphism I E f) {s : zeta_function_structure Nat_index_type ρ κ}
    (hs : s.valid_basis_conditions (modular_action_structure I E)) : eval_on_quotient f (mk_word hs) = f s :=
  structure_sigma_decomposition_and_lattice.eq hf (Quotient.out (mk_word hs)).valid hs (Quotient.mk_out (⟨hs⟩ : valid_section_bundle I E))

def reconstruct_function_from_quotient (Δ : local_data_structure_local_embedding_approximation_2 I E → ℝ) : functional_on_states_type Nat_index_type := fun {ρ κ} s =>
  Δ (@Classical.epsilon _ ⟨0⟩ fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ)
    (hs : s.valid_basis_conditions (modular_action_structure I E)), a = mk_word hs)

theorem eval_eq_delta_of_section [Fintype ρ] [DecidableEq ρ] [Fintype κ] (Δ : local_data_structure_local_embedding_approximation_2 I E → ℝ) {s : zeta_function_structure Nat_index_type ρ κ}
    (hs : s.valid_basis_conditions (modular_action_structure I E)) : reconstruct_function_from_quotient Δ s = Δ (mk_word hs) := by
  obtain ⟨_, _, _, hs', h⟩ := Classical.epsilon_spec (p := fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ)
    (_ : Fintype κ) (hs : s.valid_basis_conditions (modular_action_structure I E)), a = mk_word hs) ⟨mk_word hs, _, _, _, hs, rfl⟩
  exact congrArg Δ (h.trans (Quotient.sound (structure_sigma_decomposition_and_lattice.Le_refl s)))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient
