import Proofs.theta_function_lattice_3
import Proofs.hermitian_embedding_inject

namespace sigma_decomposition_and_lattice

open galois_stabilizer_arithmetic group_action_lifting vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField M] {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic}
  {Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ integer_lattice_vanishing_ideal_cone_geometry n)} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (pair_of_rational_vectors n)} {R : Finset (pair_of_rational_vectors n)} {F : V n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure dual_paired_basis_structure (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  psi_alpha : ∀ i j, β (u i) (u j) = 0
  psi_beta : ∀ i j, β (v i) (v j) = 0
  matrix_of_pair_index : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem dual_paired_basis_structure.ite_one_zero (alt : ∀ x y, β x y = -β y x) (G : dual_paired_basis_structure β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.psi_beta, G.matrix_of_pair_index] using congrArg (fun x => β x (v i)) ha
  · simpa [G.psi_alpha, G.matrix_of_pair_index] using congrArg (β (u i)) ha

theorem dual_paired_basis_structure.hensel_derivative_val_one_factorization (alt : ∀ x y, β x y = -β y x) (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : dual_paired_basis_structure β Λ u v) {w : W} (hΛ : w ∈ Λ)
    (hw : T.adjusted_vector_theta_function_analytic_lattice β u v w ≠ 0) : ∃ u' v' : Option κ → W, dual_paired_basis_structure β Λ u' v' := by
  have valuation_one_iff_unit : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.matrix_of_pair_index]; split_ifs <;> simp
  have greedy_orthogonal_outside : ∀ w j, β (T.adjusted_vector_theta_function_analytic_lattice β u v w) (u j) = 0 ∧ β (T.adjusted_vector_theta_function_analytic_lattice β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [T.adjusted_vector_theta_function_analytic_lattice, LinearMap.sum_apply, G.psi_alpha, G.psi_beta, G.matrix_of_pair_index, valuation_one_iff_unit]
  have char_coeff_map_range : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, T.adjusted_vector_theta_function_analytic_lattice β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => char_coeff_map_range hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => char_coeff_map_range hw (G.mem i).1 (G.mem i).2))
  have hx := greedy_orthogonal_outside w
  have hx' := mem w hΛ
  generalize T.adjusted_vector_theta_function_analytic_lattice β u v w = x at hw hx hx'
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic
    ((Λ.map (β x).toAddMonoidHom).comap (Int.castAddHom ℚ))
  have k : ∀ b ∈ Λ, ∃ z : ℤ, β x b = z * d := fun b hb => by
    obtain ⟨z, hz⟩ := (du _).1 hx' b hb
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show z ∈ _ from ⟨b, hb, hz⟩))
    exact ⟨t, by simpa using hz⟩
  have d0 : (d : ℚ) ≠ 0 := fun e => hw (nd x fun y hy => by simpa [e] using k y hy)
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := hd.ge (AddSubgroup.mem_closure_singleton_self d)
  replace y2 : β x y = d := y2
  have hy := greedy_orthogonal_outside y
  have a : β x (T.adjusted_vector_theta_function_analytic_lattice β u v y) = d := by simp [T.adjusted_vector_theta_function_analytic_lattice, hx, y2]
  have hy' := mem y parameter_y_at_least_one
  generalize T.adjusted_vector_theta_function_analytic_lattice β u v y = y at hy a hy'
  have z0 : ∀ x, β x x = 0 := fun x => by have := alt x x; linarith
  have swap_flag : ∀ {x}, (∀ j, β x (u j) = 0 ∧ β x (v j) = 0) → ∀ j, β (u j) x = 0 ∧ β (v j) x = 0 :=
    fun h j => by rw [alt (u j), alt (v j)]; simp [h]
  refine ⟨fun i => i.elim ((d : ℚ)⁻¹ • x) u, fun i => i.elim y v, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [z0, hx, swap_flag hx, G.psi_alpha]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy, swap_flag hy, G.psi_beta]
  · rintro (_ | i) (_ | j) <;> simp [a, d0, hx, swap_flag hy, G.matrix_of_pair_index]
  · rintro (_ | i)
    · refine ⟨(du _).2 fun b hb => (k b hb).imp fun z hz => ?_, hy'⟩
      simp [hz, mul_comm (z : ℚ), d0]
    · exact G.mem i

theorem existence_of_dual_paired_basis_killing_lattice [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      dual_paired_basis_structure β Λ u v ∧ ∀ w ∈ Λ, T.adjusted_vector_theta_function_analytic_lattice β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      dual_paired_basis_structure β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.hensel_derivative_val_one_factorization alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.ite_one_zero alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def double_pi_basis (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (pair_of_rational_vectors n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def alternating_bilinear_form_on_double (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (pair_of_rational_vectors n) :=
  LinearMap.mk₂ ℚ alternating_dot_product (fun _ _ _ => by simp [alternating_dot_product]; ring) (fun _ _ _ => by simp [alternating_dot_product]; ring)
    (fun _ _ _ => by simp [alternating_dot_product]; ring) fun _ _ _ => by simp [alternating_dot_product]; ring

omit [DecidableEq n] in
theorem double_pi_basis_repr (a : pair_of_rational_vectors n) : ∀ i, (double_pi_basis n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [double_pi_basis]

theorem bilinear_form_on_basis_elements (a : pair_of_rational_vectors n) (i : n) :
    alternating_dot_product a (double_pi_basis n (.inr i)) = a.1 i ∧ alternating_dot_product a (double_pi_basis n (.inl i)) = -a.2 i := by
  simp [double_pi_basis, alternating_dot_product, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem bilinear_form_is_alternating (a b : pair_of_rational_vectors n) : alternating_bilinear_form_on_double n a b = -alternating_bilinear_form_on_double n b a := by
  simp [alternating_bilinear_form_on_double, alternating_dot_product, dotProduct_comm]

omit [DecidableEq n] in
theorem lattice_membership_integer_coordinates {a : pair_of_rational_vectors n} : a ∈ integer_lattice_vanishing_ideal_cone_geometry n ↔ ∀ i, ∃ z : ℤ, (double_pi_basis n).repr a i = z := by
  simp [integer_lattice_vanishing_ideal_cone_geometry, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, double_pi_basis_repr,
    eq_comm]

theorem basis_vectors_in_lattice_sigma_decomposition_and_lattice (i) : double_pi_basis n i ∈ integer_lattice_vanishing_ideal_cone_geometry n := lattice_membership_integer_coordinates.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem bilinear_form_integer_on_lattice_sigma_decomposition_and_lattice {a b : pair_of_rational_vectors n} (ha : a ∈ integer_lattice_vanishing_ideal_cone_geometry n) (hb : b ∈ integer_lattice_vanishing_ideal_cone_geometry n) : ∃ z : ℤ, alternating_dot_product a b = z := by
  choose x hx using lattice_membership_integer_coordinates.1 ha
  choose y hy using lattice_membership_integer_coordinates.1 hb
  simp only [double_pi_basis_repr] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [alternating_dot_product, dotProduct, ← hx, ← hy]

theorem nondegenerate_on_basis {ι : Type} (v : Module.Basis ι ℚ (pair_of_rational_vectors n)) {a : pair_of_rational_vectors n} (h : ∀ i, alternating_dot_product (v i) a = 0) :
    a = 0 := by
  have : (alternating_bilinear_form_on_double n).flip a = 0 := v.ext h
  have k := fun i => (bilinear_form_is_alternating a (double_pi_basis n i)).trans (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (bilinear_form_on_basis_elements a i).1.symm.trans ((k _).trans neg_zero))
    (funext fun i => neg_eq_zero.1 ((bilinear_form_on_basis_elements a i).2.symm.trans ((k _).trans neg_zero)))

end sigma_decomposition_and_lattice
