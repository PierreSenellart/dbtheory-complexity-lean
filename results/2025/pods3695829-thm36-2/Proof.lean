import Spec
import Proof.HProgram
import Proof.HAbs
import Proof.HInv
import Proof.HShape
import Proof.Tree
import Proof.HStep1
import Proof.HStep2
import Proof.HStep2b
import Proof.HStep3
import Proof.HBack
import Proof.HFwd0
import Proof.HFwd1
import Proof.HFwd2
import Proof.HFwd3
import Proof.HFwd4
import Proof.HFwd5
import Proof.HFwd6
import Proof.HFwd7
import Proof.HFwd8
import Proof.HAbsMain
import Proof.HForm
import Proof.HInterp
import Proof.HSem
import Proof.HSem2
import Proof.HSem3
import Proof.HSem4
import Proof.HSem5
import Proof.HSem6
import Proof.HRed
import Proof.HRed2
import Proof.MAbs
import Proof.MAbs2
import Proof.MAbs3
import Proof.MAbs4
import Proof.MBits
import Proof.MRel
import Proof.MSim1
import Proof.MSim2
import Proof.MSim3
import Proof.MSim4
import Proof.MSim5
import Proof.MSim6
import Proof.MForm1
import Proof.MForm2
import Proof.MForm3
import Proof.MForm4
import Proof.MForm5
import Proof.MMain

/-- **Theorem 3.6 (2).** `WhyMultiplicity_NR[Dat]` is PSPACE-complete in data complexity:
membership for every query by an SO(TC) walk (`Mem.mem_PSPACE`), hardness for a fixed query by
a first-order reduction from QSAT (`Hard.hard`). -/
theorem main : MainStatement := ⟨Mem.mem_PSPACE, ⟨Hard.qH, Hard.hard⟩⟩
