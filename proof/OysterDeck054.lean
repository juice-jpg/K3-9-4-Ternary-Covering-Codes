import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck054OKc7776 : Span terminate 7776 7800:=spanProof terminate 7776 24 (by decide +kernel)
theorem OysterDeck054OKc7800 : Span terminate 7800 7824:=spanProof terminate 7800 24 (by decide +kernel)
theorem OysterDeck054OKc7824 : Span terminate 7824 7848:=spanProof terminate 7824 24 (by decide +kernel)
theorem OysterDeck054OKc7848 : Span terminate 7848 7872:=spanProof terminate 7848 24 (by decide +kernel)
theorem OysterDeck054OKc7872 : Span terminate 7872 7896:=spanProof terminate 7872 24 (by decide +kernel)
theorem OysterDeck054OKc7896 : Span terminate 7896 7920:=spanProof terminate 7896 24 (by decide +kernel)
theorem OysterDeck054OK : Span terminate 7776 7920:=(spanJoin (spanJoin OysterDeck054OKc7776 (spanJoin OysterDeck054OKc7800 OysterDeck054OKc7824)) (spanJoin OysterDeck054OKc7848 (spanJoin OysterDeck054OKc7872 OysterDeck054OKc7896)))
end K3.Oyster
