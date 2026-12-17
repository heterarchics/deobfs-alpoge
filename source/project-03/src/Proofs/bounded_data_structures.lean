module
public import Proofs.sparse_poly_complexity
public import Proofs.cell_solution_data
public import Proofs.pair_data_pivot_conditions

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R : Type} [CommRing R] (ν : subadditive_monotone_functional R) {s : graph_data_with_weight_condition} {ψ φ : Type}

structure hilbert_iancu_data.model_bounded {κ : Type} (L : hilbert_iancu_data κ R) (n : ℕ) : Prop where
  eqn_poly : ν.half_module.size L.G ≤ n
  poly : ν.poly_height_instance.size L.π ≤ n
  centre : ν.size L.b ≤ n
  radius : ν.size L.ρ ≤ n
  branch_inverse_value : ν.size L.ring_component ≤ n
  denom : ν.poly_height_instance.size L.D ≤ n
  num : ∀ c, ν.half_module.size (L.num c) ≤ n
  weight : ∀ c, L.wt c ≤ n

structure hilbert_iancu_auxiliary_data.model_bounded {κ : Type} {N : ℕ} (t : hilbert_iancu_auxiliary_data κ N R) (n : ℕ) : Prop where
  eqn : ∀ c, ν.half_module.size (t.χ c) ≤ n
  trace : ∀ γ, ν.poly_height_instance.size (t.τ γ) ≤ n

structure coefficient_data.model_bounded (t : coefficient_data s R) (n : ℕ) : Prop where
  core : ∀ l, ν.size (t.core l) ≤ n
  branch : ∀ l, ν.size (t.branch l) ≤ n
  left : ∀ k a c, ν.size (t.left k a c) ≤ n
  U : ν.size t.U ≤ n
  h_coefficient_2 : ν.size t.h_coefficient_2 ≤ n
  q : ν.size t.q ≤ n
  computable_inv_computable_function_closure_2 : ν.size t.computable_inv_computable_function_closure_2 ≤ n
  coefficient_def : ∀ η, ν.half_module.size (t.coefficient_def η) ≤ n
  denom : ∀ η, ν.poly_height_instance.size (t.denom η) ≤ n
  poly_coeff_map : ∀ η, ν.poly_height_instance.size (t.poly_coeff_map η) ≤ n
  degree_bound_3 : ∀ η, t.degree_bound_3 η ≤ n

structure table_data.model_bounded (t : table_data s φ R) (n : ℕ) : Prop where
  scale : ∀ f c, ν.size (t.scale f c) ≤ n
  table : ∀ f η, (t.table f η).model_bounded ν n

structure pair_data_linear_recurrence_and_polynomial_bounds.model_bounded (P : pair_data_linear_recurrence_and_polynomial_bounds R) (n : ℕ) : Prop where
  num : ν.half_module.size P.num ≤ n
  den : ν.half_module.size P.den ≤ n
  poly_ring_2 : ν.half_module.size P.poly_ring_2 ≤ n
  bivariate_poly : ν.half_module.size P.bivariate_poly ≤ n
  poly : ν.poly_height_instance.size P.n ≤ n
  term_pdlmzf : ν.poly_height_instance.size P.term_pdlmzf ≤ n
  degree_bound_3 : P.degree_bound_3 ≤ n
  inverse : ν.poly_height_instance.size P.a ≤ n
  eqn : ν.half_module.size P.χ ≤ n
  lcInv : ν.size P.lcInv ≤ n

structure cell_solution_data.model_bounded (t : cell_solution_data s φ R) (n : ℕ) : Prop where
  base : t.base.model_bounded ν n
  classes : t.classes.model_bounded ν n
  quotient : ∀ f a, ν.size (t.θ f a) ≤ n
  matrix : ∀ f a, ν.size (t.M f a) ≤ n

structure full_data_linear_recurrence_and_polynomial_bounds.model_bounded (t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ R) (n : ℕ) : Prop where
  base : t.base.model_bounded ν n
  classes : t.classes.model_bounded ν n
  pair : ∀ f, (t.pair f).model_bounded ν n
  part : ∀ f k l, ν.size (t.part f k l) ≤ n
  coeff_map_3 : ∀ f k l, ν.size (t.coeff_map_3 f k l) ≤ n

variable {ν} {m n : ℕ}

theorem hilbert_iancu_data.model_bounded.mono {κ : Type} {L : hilbert_iancu_data κ R} (h : L.model_bounded ν m) (hm : m ≤ n) : L.model_bounded ν n :=
  ⟨h.eqn_poly.trans hm, h.poly.trans hm, h.centre.trans hm, h.radius.trans hm, h.branch_inverse_value.trans hm,
    h.denom.trans hm, fun c => (h.num c).trans hm, fun c => (h.weight c).trans hm⟩

theorem hilbert_iancu_auxiliary_data.model_bounded.mono {κ : Type} {N : ℕ} {t : hilbert_iancu_auxiliary_data κ N R} (h : t.model_bounded ν m) (hm : m ≤ n) :
    t.model_bounded ν n :=
  ⟨fun c => (h.eqn c).trans hm, fun γ => (h.trace γ).trans hm⟩

theorem coefficient_data.model_bounded.mono {t : coefficient_data s R} (h : t.model_bounded ν m) (hm : m ≤ n) : t.model_bounded ν n :=
  ⟨fun l => (h.core l).trans hm, fun l => (h.branch l).trans hm, fun k a c => (h.left k a c).trans hm,
    h.U.trans hm, h.h_coefficient_2.trans hm, h.q.trans hm, h.computable_inv_computable_function_closure_2.trans hm, fun η => (h.coefficient_def η).trans hm,
    fun η => (h.denom η).trans hm, fun η => (h.poly_coeff_map η).trans hm, fun η => (h.degree_bound_3 η).trans hm⟩

theorem table_data.model_bounded.mono {t : table_data s φ R} (h : t.model_bounded ν m) (hm : m ≤ n) : t.model_bounded ν n :=
  ⟨fun f c => (h.scale f c).trans hm, fun f η => (h.table f η).mono hm⟩

theorem pair_data_linear_recurrence_and_polynomial_bounds.model_bounded.mono {P : pair_data_linear_recurrence_and_polynomial_bounds R} (h : P.model_bounded ν m) (hm : m ≤ n) : P.model_bounded ν n :=
  ⟨h.num.trans hm, h.den.trans hm, h.poly_ring_2.trans hm, h.bivariate_poly.trans hm, h.poly.trans hm,
    h.term_pdlmzf.trans hm, h.degree_bound_3.trans hm, h.inverse.trans hm, h.eqn.trans hm, h.lcInv.trans hm⟩

theorem cell_solution_data.model_bounded.mono {t : cell_solution_data s φ R} (h : t.model_bounded ν m) (hm : m ≤ n) : t.model_bounded ν n :=
  ⟨h.base.mono hm, h.classes.mono hm, fun f a => (h.quotient f a).trans hm, fun f a => (h.matrix f a).trans hm⟩

theorem full_data_linear_recurrence_and_polynomial_bounds.model_bounded.mono {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ R} (h : t.model_bounded ν m) (hm : m ≤ n) : t.model_bounded ν n :=
  ⟨h.base.mono hm, h.classes.mono hm, fun f => (h.pair f).mono hm, fun f k l => (h.part f k l).trans hm,
    fun f k l => (h.coeff_map_3 f k l).trans hm⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
