module
public import Proofs.height_bound_definitions
public import Proofs.rational_place_multiplicity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

theorem degenerate_case_coprime_zero_sum_implies_unit : degenerate_case_statement := by
  refine ⟨fun a h0 hg i => ?_, log_discr_is_zero⟩
  have h1 : a 1 = -a 0 := by omega
  have cubic_diophantine_bound_for_helper_fn : ∀ j : Fin 2, (a j).natAbs = (a 0).natAbs :=
    Fin.forall_fin_two.2 ⟨rfl, by rw [h1, Int.natAbs_neg]⟩
  have hd : a i ∣ Finset.univ.gcd a :=
    Finset.dvd_gcd fun j _ => Int.natAbs_dvd_natAbs.1 (by rw [cubic_diophantine_bound_for_helper_fn i, cubic_diophantine_bound_for_helper_fn j])
  rw [hg] at hd
  exact Int.isUnit_iff_abs_eq.1 (isUnit_of_dvd_one hd)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
