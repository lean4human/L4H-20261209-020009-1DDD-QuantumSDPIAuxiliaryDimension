import Target
import SDPIProof

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have he := (h 8 8 (by norm_num) (by norm_num) SDPI.depChannel 2 2 1 8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have hb : BddAbove (insert 0 (qsdpiCMIRatios SDPI.depChannel 2 8)) := by
    by_contra hnot
    have hz := Real.sSup_of_not_bddAbove hnot
    change qsdpiEtaCMI SDPI.depChannel 2 8=0 at hz
    rw [←he] at hz
    exact (ne_of_gt SDPI.ratios_one_positive) hz
  have hl := le_csSup hb SDPI.bell_ratio_member
  change _ ≤ qsdpiEtaCMI SDPI.depChannel 2 8 at hl
  rw [←he] at hl
  exact (not_lt_of_ge (hl.trans SDPI.eta_one_upper)) SDPI.scalar_witness.2
